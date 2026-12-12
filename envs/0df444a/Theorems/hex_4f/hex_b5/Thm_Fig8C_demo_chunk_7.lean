-- Prove2me | Theorems.hex_4f.hex_b5.Thm_Fig8C_demo_chunk_7
-- name    : Fig8C.demo_chunk_7
-- status  : Proved
-- author  : @xuanji
-- created : 2026-12-12T20:00:36.051984+00:00
-- url     : https://prove2.me/theorems/4fb5f75c-f299-500a-8b5a-336dadfd11bd
-- title:
--   Figure-eight vs demo curve: block 7
-- statement:
--   Let $X_{7}$ be the box of the figure-eight shooting certificate after $280$ integration steps (`Fig8Shooting_Data`), and let $A_{7}, B_{7}, C_{7}$ be enclosures of $(\cos, \sin)$ of the angles $(2\cdot280+1)\alpha$, $(1599-2\cdot280)\alpha$, $(1601+2\cdot280)\alpha$ with $\alpha = \pi/4800$ (`Fig8Shooting_Demo`). Running `runD` for 40 steps of length $h = \tau_0/400$, $\tau_0 = 6.32591398/12$, which checks on every a-priori box that the three bodies are within $1/100$ of the demo curve at the cursor angles, succeeds and returns exactly the next block's data:
--   $$\mathrm{runD}(X_{7}, A_{7}, B_{7}, C_{7}; 40) = \mathrm{some}\,(X_{8}, A_{8}, B_{8}, C_{8}).$$
--   This is one of ten blocks used to prove that the figure-eight stays within 1/100 of the demo curve; the identity is a finite integer computation, proved by kernel evaluation.
-- source:
--   Kernel-checked step of the own computer-assisted comparison of the figure-eight with https://dangries.com/rectangleworld/demos/nBody/

import Definitions.hex_b4.hex_56.Def_Fig8Shooting_Demo

open Fig8C

theorem Fig8C.demo_chunk_7 : runD hd 40 X7 DA7 DB7 DC7 = some (X8, DA8, DB8, DC8) := by sorry
