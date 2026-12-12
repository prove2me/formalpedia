-- Prove2me | Theorems.hex_6f.hex_5d.Thm_CovariantQECGeometry_barnum_knill_dephasing_exact_saturation
-- name    : CovariantQECGeometry.barnum_knill_dephasing_exact_saturation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:49:35.089401+00:00
-- url     : https://prove2.me/theorems/6f5d9c9b-dd92-593e-a6df-eabe86d5203d
-- title:
--   Barnum knill dephasing exact saturation: 12. Exact saturation of the sharpened dephasing Barnum-Knill bound (K - 1 denominator)
-- statement:
--   12. Exact saturation of the sharpened dephasing Barnum-Knill bound (K - 1 denominator)
--       and strict improvement over the general K^2 - 1 bound for every K >= 2 and F < 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CovariantQECGeometry.barnum_knill_dephasing_exact_saturation` from `src/lean/CovariantQECGeometry.lean` (`ARR-2026-79JHQ5H88Q9BFTV5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry", AIRR.SCIENCE record ARR-2026-79JHQ5H88Q9BFTV5, https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/ — src/lean/CovariantQECGeometry.lean#L297-L312

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem CovariantQECGeometry.barnum_knill_dephasing_exact_saturation (K a b p q : Int) (hK : 2 ≤ K) (hpq : p < q) :
    (a * (K - 1) + b) ^ 2 * (K - 1) + (b * K - (a * (K - 1) + b)) ^ 2
      = (a ^ 2 * (K - 1) + b ^ 2) * K * (K - 1)
    ∧ (q - p) ^ 2 * (K - 1) < (q - p) ^ 2 * (K ^ 2 - 1) := by sorry
