-- Prove2me | Theorems.hex_6b.hex_f6.Thm_Fig8C_curv_chunk_9
-- name    : Fig8C.curv_chunk_9
-- status  : Proved
-- author  : @xuanji
-- created : 2026-12-12T15:56:28.091027+00:00
-- url     : https://prove2.me/theorems/6bf6dcb6-2044-51b0-9394-9dcfa6c60ae1
-- title:
--   Figure-eight curvature certificate: block 9
-- statement:
--   Running the verified interval integrator `run` of `Fig8Shooting_Checker` for 40 steps of length $h=\tau_0/400$, $\tau_0 = 6.32591398/12$, from the certificate box $X_{9}$ (data in `Fig8Shooting_Data`), with the curvature check `chkCurvFar` of `Fig8Shooting_Curv` on every a-priori box, succeeds and returns exactly $X_{10}$:
--   $$\mathrm{run}(X_{9}; 40) = \mathrm{some}\,X_{10}.$$
--   Together the ten blocks show that along the arc $[0,\tau_0]$ of the figure-eight the velocity--acceleration cross products of the bodies have fixed signs, which yields convexity of the lobes. The identity is a finite integer computation, proved by kernel evaluation.
-- source:
--   Kernel-checked step of the computer-assisted proof of the convexity of the figure-eight lobes (Fujiwara--Montgomery, Pacific J. Math. 219 (2005) 271-283, https://arxiv.org/abs/math/0405014)

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data
import Definitions.hex_a8.hex_19.Def_Fig8Shooting_Curv

open Fig8C

theorem Fig8C.curv_chunk_9 : run hd chkCurvFar 40 X9 = some X10 := by sorry
