-- Prove2me | Theorems.hex_be.hex_06.Thm_RechtReHigherDegrees_refute_m6_n6
-- name    : RechtReHigherDegrees.refute_m6_n6
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:25:41.85777+00:00
-- url     : https://prove2.me/theorems/be06bd28-44bf-542f-a6ce-cbae06d2b1c9
-- title:
--   Refute m6 n6: Theorem 2: Exact rational refutation at (m=6, n=6, lam=2): f_{6,6}(2) = -176/125 < -1
-- statement:
--   Theorem 2: Exact rational refutation at (m=6, n=6, lam=2): f_{6,6}(2) = -176/125 < -1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RechtReHigherDegrees.refute_m6_n6` from `lean/RechtReHigherDegrees.lean` (`ARR-2026-361KBXV4HJ99VSD5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Phase Transitions n_*(6) = 8 and n_*(7) = 11, Exact Word-Wise 2x2 Transfer-Matrix Law, and Constructive Upper-Bound Refutations (m >= 20) for the Recht-Re", AIRR.SCIENCE record ARR-2026-361KBXV4HJ99VSD5, https://airr.science/papers/ARR-2026-361KBXV4HJ99VSD5/ — lean/RechtReHigherDegrees.lean#L81-L87

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem RechtReHigherDegrees.refute_m6_n6 :
    validFamily 6 2 1 ∧
    transferDen 6 6 1 > 0 ∧
    transferNum 6 6 2 1 * 125 = transferDen 6 6 1 * (-176) ∧
    transferNum 6 6 2 1 < -transferDen 6 6 1 := by sorry
