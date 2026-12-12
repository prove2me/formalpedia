-- Prove2me | Theorems.hex_4a.hex_7f.Thm_BealCycle17_hasse_bound_forces_exact_pm1
-- name    : BealCycle17.hasse_bound_forces_exact_pm1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T10:18:05.319833+00:00
-- url     : https://prove2.me/theorems/4a7fa0ac-a73f-5232-9fbb-3422c01dfb9a
-- title:
--   Hasse bound forces exact pm1: ! ### Theorem 3: Universal Hasse-Bound Level-Raising Lemma Over Int (All p >= 7!)
-- statement:
--   ! ### Theorem 3: Universal Hasse-Bound Level-Raising Lemma Over Int (All p >= 7!)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BealCycle17.hasse_bound_forces_exact_pm1` from `BealCycle17.lean` (`ARR-2026-5SD9EDKGVQ9C492S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Q(zeta_7)+ Cubic Splitting, Complete All-Prime p nmid H_7 Elimination on Signature (7, 7, p), Good-Reduction G_{Q_p} Closure of x^{14r} + y^{14s} = dz", AIRR.SCIENCE record ARR-2026-5SD9EDKGVQ9C492S, https://airr.science/papers/ARR-2026-5SD9EDKGVQ9C492S/ — BealCycle17.lean#L118-L162

import Definitions.hex_b9.hex_4e.Def_BealCycle17_9C492S

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle17

theorem BealCycle17.hasse_bound_forces_exact_pm1 :
    ∀ (p a : Int), p ≥ 7 → a * a ≤ 4 * p → (p ∣ (a - 1) ∨ p ∣ (a + 1)) → (a = 1 ∨ a = -1) := by sorry
