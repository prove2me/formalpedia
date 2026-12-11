-- Prove2me | Theorems.hex_98.hex_67.Thm_FunctionalBatchCodes_T12_in_hyperplane_two_layer_recovery_f4
-- name    : FunctionalBatchCodes.T12_in_hyperplane_two_layer_recovery_f4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:13:23.648994+00:00
-- url     : https://prove2.me/theorems/9867e8b8-888e-5b4b-ac9e-ec8cb9c2e625
-- title:
--   T12 in hyperplane two layer recovery f4: T12: Exact Hyperplane-Concentrated In-Hyperplane Recovery Identity Over F_4 (Theorem 2 Part b!):
-- statement:
--   T12: Exact Hyperplane-Concentrated In-Hyperplane Recovery Identity Over F_4 (Theorem 2 Part b!):
--       For any distinct nonzero alpha, beta in F_4*, two servers sigma = x + alpha*e and
--       sigma' = (beta/alpha)*y + beta*e satisfy (beta/alpha)*sigma + sigma' = (beta/alpha)*(x + y) + 0*e in H_0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FunctionalBatchCodes.T12_in_hyperplane_two_layer_recovery_f4` from `src/lean/FunctionalBatchCodesCert.lean` (`ARR-2026-1QB4NWGYYC82GB9P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Characteristic-2 Two-Layer Recovery, Even-q Double-Projective-Simplex Batch Codes, and Deterministic Polynomial-Time Locality-2 Recovery", AIRR.SCIENCE record ARR-2026-1QB4NWGYYC82GB9P, https://airr.science/papers/ARR-2026-1QB4NWGYYC82GB9P/ (DOI: 10.5281/zenodo.24644566) — src/lean/FunctionalBatchCodesCert.lean#L157-L170

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem FunctionalBatchCodes.T12_in_hyperplane_two_layer_recovery_f4 :
    ∀ alpha beta x y : Fin 4,
      alpha ≠ 0 → beta ≠ 0 → alpha ≠ beta →
      let ratio := f4Mul beta (f4Inv alpha)
      let sig_coord := x
      let sig_h := alpha
      let sig2_coord := f4Mul ratio y
      let sig2_h := beta
      f4Add (f4Mul ratio sig_coord) sig2_coord = f4Mul ratio (f4Add x y) ∧
      f4Add (f4Mul ratio sig_h) sig2_h = 0 := by sorry
