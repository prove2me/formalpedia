-- Prove2me | Theorems.hex_58.hex_c3.Thm_BealCycle17_qzeta7plus_exact_roots_and_discriminants
-- name    : BealCycle17.qzeta7plus_exact_roots_and_discriminants
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T10:17:06.267154+00:00
-- url     : https://prove2.me/theorems/58c3ad4f-cf96-5008-99ae-1aade98cd57d
-- title:
--   Qzeta7plus exact roots and discriminants: ! ### Theorem 1: Q(E_0[2]) = Q(zeta_7)^+ for 196a1, 392c1, and 392f1
-- statement:
--   ! ### Theorem 1: Q(E_0[2]) = Q(zeta_7)^+ for 196a1, 392c1, and 392f1
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BealCycle17.qzeta7plus_exact_roots_and_discriminants` from `BealCycle17.lean` (`ARR-2026-5SD9EDKGVQ9C492S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Q(zeta_7)+ Cubic Splitting, Complete All-Prime p nmid H_7 Elimination on Signature (7, 7, p), Good-Reduction G_{Q_p} Closure of x^{14r} + y^{14s} = dz", AIRR.SCIENCE record ARR-2026-5SD9EDKGVQ9C492S, https://airr.science/papers/ARR-2026-5SD9EDKGVQ9C492S/ — BealCycle17.lean#L85-L93

import Definitions.hex_b9.hex_4e.Def_BealCycle17_9C492S

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle17

theorem BealCycle17.qzeta7plus_exact_roots_and_discriminants :
    z7EvalCubic (-1) (-2) 1 (0, -1, 0) = (0, 0, 0) ∧
    z7EvalCubic (-1) (-2) 1 (2, 0, -1) = (0, 0, 0) ∧
    z7EvalCubic (-1) (-16) 29 (4, 1, -2) = (0, 0, 0) ∧
    z7EvalCubic 0 (-7) 7 (1, -2, -1) = (0, 0, 0) ∧
    cubicDisc (-1) (-2) 1 = 7 * 7 ∧
    cubicDisc (-1) (-16) 29 = 49 * 49 ∧
    cubicDisc 0 (-7) 7 = 7 * 7 := by sorry
