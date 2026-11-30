-- Prove2me | Theorems.hex_8a.hex_76.Thm_PvsNP_VersionSpace_compatible_witness_encodes_extension
-- name    : PvsNP.VersionSpace.compatible_witness_encodes_extension
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T14:02:59.258545+00:00
-- url     : https://prove2.me/theorems/8a769175-6965-4c9a-ac4f-f0349f8ab05e
-- title:
--   A compatible witness encodes the extended version space
-- statement:
--   Fix a finite family of Boolean predictors. Starting with the predictors agreeing with a given witness on a prefix, require their outputs to agree with a fixed prediction on an adjoining interval and with one observed bit at the interval end. If a predictor satisfies these constraints, then the extended set is exactly the family agreeing with that predictor through the observed bit.
-- source:
--   Finite prefix-witness compression for the exact version-space update in a one-pass small-circuit decision procedure.

import Mathlib

theorem PvsNP.VersionSpace.compatible_witness_encodes_extension {Code : Type} (allowed : Finset Code) (output : Code → ℕ → Bool)
    (witness next : Code) (predict : ℕ → Bool) (start stop : ℕ) (observed : Bool)
    (ordered : start ≤ stop)
    (compatible : next ∈ allowed.filter (fun c =>
      (∀ x : Fin start, output c x = output witness x) ∧
      (∀ x : Fin stop, start ≤ x.val → output c x = predict x) ∧
      output c stop = observed)) :
    allowed.filter (fun c => ∀ x : Fin (stop + 1), output c x = output next x) =
      allowed.filter (fun c =>
        (∀ x : Fin start, output c x = output witness x) ∧
        (∀ x : Fin stop, start ≤ x.val → output c x = predict x) ∧
        output c stop = observed) := by sorry
