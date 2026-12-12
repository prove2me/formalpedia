-- Prove2me | Theorems.hex_8d.hex_96.Thm_Fig8C_curv_chunk_6
-- name    : Fig8C.curv_chunk_6
-- status  : Proved
-- author  : @xuanji
-- created : 2026-12-12T15:56:27.689999+00:00
-- url     : https://prove2.me/theorems/8d968d92-9a1b-578b-ab44-b6e38e03bb4b
-- title:
--   Figure-eight curvature certificate: block 6
-- statement:
--   Running the verified interval integrator `run` of `Fig8Shooting_Checker` for 40 steps of length $h=\tau_0/400$, $\tau_0 = 6.32591398/12$, from the certificate box $X_{6}$ (data in `Fig8Shooting_Data`), with the curvature check `chkCurvFar` of `Fig8Shooting_Curv` on every a-priori box, succeeds and returns exactly $X_{7}$:
--   $$\mathrm{run}(X_{6}; 40) = \mathrm{some}\,X_{7}.$$
--   Together the ten blocks show that along the arc $[0,\tau_0]$ of the figure-eight the velocity--acceleration cross products of the bodies have fixed signs, which yields convexity of the lobes. The identity is a finite integer computation, proved by kernel evaluation.
-- source:
--   Kernel-checked step of the computer-assisted proof of the convexity of the figure-eight lobes (Fujiwara--Montgomery, Pacific J. Math. 219 (2005) 271-283, https://arxiv.org/abs/math/0405014)

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data
import Definitions.hex_a8.hex_19.Def_Fig8Shooting_Curv

open Fig8C

theorem Fig8C.curv_chunk_6 : run hd chkCurvFar 40 X6 = some X7 := by sorry
