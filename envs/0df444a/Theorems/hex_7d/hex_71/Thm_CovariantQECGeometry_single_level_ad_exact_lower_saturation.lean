-- Prove2me | Theorems.hex_7d.hex_71.Thm_CovariantQECGeometry_single_level_ad_exact_lower_saturation
-- name    : CovariantQECGeometry.single_level_ad_exact_lower_saturation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:50:10.57832+00:00
-- url     : https://prove2.me/theorems/7d71dec7-c01f-5b6a-93aa-4855dd324e15
-- title:
--   Single level ad exact lower saturation: 21. Exact lower-endpoint saturation of Theorem 5.1 for all K >= 2 and all p = 1 - (a/b)^2
-- statement:
--   21. Exact lower-endpoint saturation of Theorem 5.1 for all K >= 2 and all p = 1 - (a/b)^2
--       by single-level amplitude damping: sqrt(F_e) = (a + (K-1)*b)/(K*b) satisfies
--       (K*sqrt(F_e) - (K-1))^2 = (a/b)^2 = F_wc and exact numerator gap K*b - (a + (K-1)*b) = b - a.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CovariantQECGeometry.single_level_ad_exact_lower_saturation` from `src/lean/CovariantQECGeometry.lean` (`ARR-2026-79JHQ5H88Q9BFTV5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry", AIRR.SCIENCE record ARR-2026-79JHQ5H88Q9BFTV5, https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/ — src/lean/CovariantQECGeometry.lean#L430-L439

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem CovariantQECGeometry.single_level_ad_exact_lower_saturation (K a b : Int) (hK : 2 ≤ K) (hb : 0 < b) :
    let numSqrtFe := a + (K - 1) * b
    let denSqrtFe := K * b
    (K * numSqrtFe - (K - 1) * denSqrtFe) ^ 2 = (K * a) ^ 2
    ∧ denSqrtFe - numSqrtFe = b - a
    ∧ 0 < denSqrtFe := by sorry
