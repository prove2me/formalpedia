-- Prove2me | Theorems.hex_6e.hex_80.Thm_HlawkaSchatten_DiagonalCutoff12_real_three_w010
-- name    : HlawkaSchatten.DiagonalCutoff12.real_three_w010
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T01:41:57.354983+00:00
-- url     : https://prove2.me/theorems/6e80f44b-4013-4b45-a94f-9c53580817a2
-- title:
--   Sharp real-three-dimensional Hlawka bound for 29/2 <= p <= 59/4
-- statement:
--   For every real exponent $p\in[29/2,59/4]$ and all $x,y,z\in\mathbb R^3$, let $S=\|x\|_p+\|y\|_p+\|z\|_p$, $T=\|x+y+z\|_p$, and $G=2S-\|x+y\|_p-\|x+z\|_p-\|y+z\|_p$. Then $S-T\le K_pG$, where $K_p$ is the maximum cyclic ratio from the diagonal Hlawka campaign. This is one of sixteen adjoining exponent intervals covering $[12,16]$.
-- source:
--   Sharp diagonal Hlawka cutoff-12 extension of https://prove2.me/theorems/7fe6f02d-65e5-4c21-9796-c83889b29b9d . The proof retains the total-norm/pair-main coupling during localization and uses the previously proved curvature criterion. Generic contributions by Ezzeri Esa, bwdaugherty and Yuxuan Xu retain their Apache-2.0 attribution.

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem HlawkaSchatten.DiagonalCutoff12.real_three_w010 (p : ℝ) (hpa : (29/2 : ℝ) ≤ p) (hpb : p ≤ (59/4 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
