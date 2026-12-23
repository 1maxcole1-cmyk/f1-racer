# F1 Racer

**Monaco**

![Flying around Monaco](monaco-flyover.gif)

![Racing along the harbour in Monaco](monaco.gif)

**Las Vegas**

![Las Vegas gameplay](lasvegas.gif)

**Baku**

![Baku gameplay](baku.gif)

A 3D Formula 1 style racing game that runs in the browser, built in [PlayCanvas](https://playcanvas.com).
The track, cars, physics, AI and HUD live in one script: [`f1-game.mjs`](f1-game.mjs).

## What's in it

- Circuits inspired by real tracks, scaled to real lengths, plus a track builder and random tracks
- Full 20 car grid with qualifying, flags, tyre rule and a safety car
- Championship season, virtual safety car, changing weather and a race engineer on team radio
- DRS zones, car damage with flying debris, pit crews and a TV helicopter
- Driver creator
- TV style intro, starting grid, captions and trackside cameras
- Cars, trackside scenery and textures built in code
- Real world scenery from OpenStreetMap, with tunnels, bridges and grandstands
- Optional Google photorealistic 3D tiles, with its own small 3D Tiles and GLB reader

## The Monaco city look

Press **F** during a Monaco race to fly around the city.

- Near the track, the scan is swapped for about 300 rebuilt buildings on their real map footprints, with balconies, shutters, awnings and shopfronts
- Windows show a room behind the glass, with depth, worked out in the shader (no extra geometry)
- Walls, road, kerbs and barriers pick up dirt, streaks and wear, so no surface is one flat colour
- Stone retaining walls with ivy hold up the upper road at the hairpin
- Streets are filled with parked cars, scooters, street lamps, cafe tables, flags, trees and grandstand crowds
- Big meshes are cut into squares, so the graphics card skips what is out of view
- Further away, the scanned 3D city is lit by a real sun, with shadows across the streets
- The sky is calculated from how sunlight scatters in air, with clouds on top
- The harbour is real-time water that reflects the city
- Boats that came out melted in the scan are found automatically and swapped for clean yachts
- About 2,500 city tiles are merged into about 20 pieces, which made it several times faster
- Photo-scanned asphalt, clear coat car paint and finer fencing

## Running it

This repo holds the game code, not the whole PlayCanvas project. To run it, add `f1-game.mjs` to a
PlayCanvas project as a script. The map data files (`osm-<track>.json`) are not included.

The 3D tiles need your own [Cesium ion](https://cesium.com/ion) token in the `G3D` object.

## Credits

The PlayCanvas project started from PlayCanvas's vehicle physics example.
Map data © OpenStreetMap contributors. 3D city imagery in the clips: Google.
Asphalt, stucco, stone, grass, roof tile and paving textures: [Poly Haven](https://polyhaven.com) (CC0).
