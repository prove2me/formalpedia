-- Prove2me | Theorems.hex_6c.hex_98.Thm_Fig8C_demo_chunk_2
-- name    : Fig8C.demo_chunk_2
-- status  : Proved
-- author  : @xuanji
-- created : 2026-12-12T20:00:36.120149+00:00
-- url     : https://prove2.me/theorems/6c981dc0-4cdf-5d54-ab29-022705d7752e
-- title:
--   Figure-eight vs demo curve: block 2
-- statement:
--   Let $X_{2}$ be the box of the figure-eight shooting certificate after $80$ integration steps (`Fig8Shooting_Data`), and let $A_{2}, B_{2}, C_{2}$ be enclosures of $(\cos, \sin)$ of the angles $(2\cdot80+1)\alpha$, $(1599-2\cdot80)\alpha$, $(1601+2\cdot80)\alpha$ with $\alpha = \pi/4800$ (`Fig8Shooting_Demo`). Running `runD` for 40 steps of length $h = \tau_0/400$, $\tau_0 = 6.32591398/12$, which checks on every a-priori box that the three bodies are within $1/100$ of the demo curve at the cursor angles, succeeds and returns exactly the next block's data:
--   $$\mathrm{runD}(X_{2}, A_{2}, B_{2}, C_{2}; 40) = \mathrm{some}\,(X_{3}, A_{3}, B_{3}, C_{3}).$$
--   This is one of ten blocks used to prove that the figure-eight stays within 1/100 of the demo curve; the identity is a finite integer computation, proved by kernel evaluation.
-- source:
--   Kernel-checked step of the own computer-assisted comparison of the figure-eight with https://dangries.com/rectangleworld/demos/nBody/

import Definitions.hex_b4.hex_56.Def_Fig8Shooting_Demo

open Fig8C

theorem Fig8C.demo_chunk_2 : runD hd 40 X2 DA2 DB2 DC2 = some (X3, DA3, DB3, DC3) := by sorry
