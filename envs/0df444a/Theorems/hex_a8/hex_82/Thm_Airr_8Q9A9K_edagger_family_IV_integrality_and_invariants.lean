-- Prove2me | Theorems.hex_a8.hex_82.Thm_Airr_8Q9A9K_edagger_family_IV_integrality_and_invariants
-- name    : Airr_8Q9A9K.edagger_family_IV_integrality_and_invariants
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:20:40.054591+00:00
-- url     : https://prove2.me/theorems/a88237cd-a857-56a3-90b7-21d4c1c5ce6c
-- title:
--   Edagger family IV integrality and invariants: Theorem 9: Global minimal Level-3 Frey curve E^dagger_{x,y} (Family IV: 4|x, 3|z):
-- statement:
--   Theorem 9: Global minimal Level-3 Frey curve E^dagger_{x,y} (Family IV: 4|x, 3|z):
--       Integrality of a4 = (x0+1)/3 and a6 = (12*x0 - y^2 - 23)/108 and exact invariants
--       c4 = -16*x0, c6 = 8*y^2, 27 * Delta = -((4*x0)^3 + y^4).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8Q9A9K.edagger_family_IV_integrality_and_invariants` from `lean/BealLevel3Collapse.lean` (`ARR-2026-1Y5Y150A8M8Q9A9K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Elimination of the 2|z and 3|z Branches of x^3 + y^{4m} = z^p, Universal Irreducibility on X_0(13), and Higher-Order Non-FLT Blocking Primes", AIRR.SCIENCE record ARR-2026-1Y5Y150A8M8Q9A9K, https://airr.science/papers/ARR-2026-1Y5Y150A8M8Q9A9K/ — lean/BealLevel3Collapse.lean#L536-L645

import Definitions.hex_25.hex_9b.Def_BealLevel3Collapse_8Q9A9K

open Airr_8Q9A9K

theorem Airr_8Q9A9K.edagger_family_IV_integrality_and_invariants
    (x0 y z27 : Int) (hy_odd : y % 2 = 1) (hy3 : ¬(3 ∣ y))
    (heq : (4 * x0) ^ 3 + y ^ 4 = 27 * z27) :
    3 ∣ (x0 + 1) ∧ 108 ∣ (12 * x0 - y ^ 2 - 23) ∧
    (∀ a4 a6 : Int, 3 * a4 = x0 + 1 → 108 * a6 = 12 * x0 - y ^ 2 - 23 →
      let b2 := (4 : Int)
      let b4 := 2 * a4
      let b6 := 1 + 4 * a6
      let b8 := 4 * a6 + 1 - a4 ^ 2
      let c4 := b2 ^ 2 - 24 * b4
      let c6 := -b2 ^ 3 + 36 * b2 * b4 - 216 * b6
      let Δ := -b2 ^ 2 * b8 - 8 * b4 ^ 3 - 27 * b6 ^ 2 + 9 * b2 * b4 * b6
      c4 = -16 * x0 ∧ c6 = 8 * y ^ 2 ∧ 27 * Δ = -((4 * x0) ^ 3 + y ^ 4)) := by sorry
