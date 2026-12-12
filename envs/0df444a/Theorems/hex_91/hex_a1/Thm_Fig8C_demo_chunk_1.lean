-- Prove2me | Theorems.hex_91.hex_a1.Thm_Fig8C_demo_chunk_1
-- name    : Fig8C.demo_chunk_1
-- status  : Proved
-- author  : @xuanji
-- created : 2026-12-12T20:00:36.848683+00:00
-- url     : https://prove2.me/theorems/91a1068a-33ae-5cd6-8081-84905a8d602e
-- title:
--   Figure-eight vs demo curve: block 1
-- statement:
--   Let $X_{1}$ be the box of the figure-eight shooting certificate after $40$ integration steps (`Fig8Shooting_Data`), and let $A_{1}, B_{1}, C_{1}$ be enclosures of $(\cos, \sin)$ of the angles $(2\cdot40+1)\alpha$, $(1599-2\cdot40)\alpha$, $(1601+2\cdot40)\alpha$ with $\alpha = \pi/4800$ (`Fig8Shooting_Demo`). Running `runD` for 40 steps of length $h = \tau_0/400$, $\tau_0 = 6.32591398/12$, which checks on every a-priori box that the three bodies are within $1/100$ of the demo curve at the cursor angles, succeeds and returns exactly the next block's data:
--   $$\mathrm{runD}(X_{1}, A_{1}, B_{1}, C_{1}; 40) = \mathrm{some}\,(X_{2}, A_{2}, B_{2}, C_{2}).$$
--   This is one of ten blocks used to prove that the figure-eight stays within 1/100 of the demo curve; the identity is a finite integer computation, proved by kernel evaluation.
-- source:
--   Kernel-checked step of the own computer-assisted comparison of the figure-eight with https://dangries.com/rectangleworld/demos/nBody/

import Definitions.hex_b4.hex_56.Def_Fig8Shooting_Demo

open Fig8C

theorem Fig8C.demo_chunk_1 : runD hd 40 X1 DA1 DB1 DC1 = some (X2, DA2, DB2, DC2) := by sorry
