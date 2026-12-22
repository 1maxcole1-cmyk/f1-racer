# F1 Racer

**Las Vegas**

![Las Vegas gameplay](lasvegas.gif)

**Monaco**

![Monaco gameplay](monaco.gif)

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

## Running it

This repo holds the game code, not the whole PlayCanvas project. To run it, add `f1-game.mjs` to a
PlayCanvas project as a script. The map data files (`osm-<track>.json`) are not included.

The 3D tiles need your own [Cesium ion](https://cesium.com/ion) token in the `G3D` object.

## Credits

The PlayCanvas project started from PlayCanvas's vehicle physics example.
Map data © OpenStreetMap contributors. 3D city imagery in the clips: Google.
