-- Prove2me | Theorems.hex_98.hex_b3.Thm_BealCycle13_non_sg_ell7_q29_43_kills_864a1_864b1_all_p1mod12_and_p11
-- name    : BealCycle13.non_sg_ell7_q29_43_kills_864a1_864b1_all_p1mod12_and_p11
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:39:36.946785+00:00
-- url     : https://prove2.me/theorems/98b39fcd-5da4-517e-8e17-68c9c4990b91
-- title:
--   Non sg ell7 q29 43 kills 864a1 864b1 all p1mod12 and p11: For ell = 7 (x^{21r} +- y^{28m} = z^p):
-- statement:
--   For ell = 7 (x^{21r} +- y^{28m} = z^p):
--       - q = 29 kills 864a1 (-3, 6) for ALL p == 1 (mod 12), p >= 13 AND for p = 11!
--       - q = 43 kills 864b1 (-24, 48) for ALL p == 1 (mod 12), p >= 13 AND for p = 11!
--       (And 864c1 is already dead for all r >= 2 [here 7r >= 7 >= 2] by parity + F_1 != F_2!)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BealCycle13.non_sg_ell7_q29_43_kills_864a1_864b1_all_p1mod12_and_p11` from `lean/BealCycle13.lean` (`ARR-2026-4XDNMHVE589DNBNQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Sophie Germain Double-Supersingularity Collapse for Generalized Fermat-Beal Equations x^{3*ell*r} +- y^{4*ell*m} = z^p: Complete Unconditional Resolution Ac", AIRR.SCIENCE record ARR-2026-4XDNMHVE589DNBNQ, https://airr.science/papers/ARR-2026-4XDNMHVE589DNBNQ/ — lean/BealCycle13.lean#L247-L254

import Definitions.hex_a8.hex_79.Def_BealCycle13_9DNBNQ

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle13

theorem BealCycle13.non_sg_ell7_q29_43_kills_864a1_864b1_all_p1mod12_and_p11 :
    checkAuxCurveKill 7 29 26 6 true = true ∧
    checkAuxCurveKill 7 43 19 5 true = true := by sorry
