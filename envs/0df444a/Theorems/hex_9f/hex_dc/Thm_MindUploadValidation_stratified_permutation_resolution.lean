-- Prove2me | Theorems.hex_9f.hex_dc.Thm_MindUploadValidation_stratified_permutation_resolution
-- name    : MindUploadValidation.stratified_permutation_resolution
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:42:24.948828+00:00
-- url     : https://prove2.me/theorems/9fdce388-7964-5183-9049-98d0900bc2c7
-- title:
--   Resolution and ties in an exhaustive stratified individual-correspondence test
-- statement:
--   An individual-identification score is evaluated on every admissible correspondence assignment, permuting only within prespecified strata. If stratum $j$ contains $n_j$ individuals, the assignments are the product of the corresponding permutation groups. Let $K$ be their number and $b$ the number of assignments whose score is at least the observed score, including ties. Show that
--
--   $$K=\prod_j n_j!,\qquad \frac bK\ge\frac1K,$$
--
--   with equality precisely when no other assignment has score at least the observed score. This describes arithmetic resolution, not test power or the scientific validity of the exchangeability assumption.
-- source:
--   https://github.com/yasufumi-nakata/mind-upload/blob/dda96aa4a9c0dd23a20d178ab84ca298f0020b9d/validation.html#protocol (Step 6, exhaustive p-values and individual-count limits)

import Mathlib
open scoped BigOperators

namespace MindUploadValidation

theorem stratified_permutation_resolution
    {s : ℕ} (n : Fin s → ℕ)
    (T : (∀ j : Fin s, Equiv.Perm (Fin (n j))) → ℝ)
    (observed : ∀ j : Fin s, Equiv.Perm (Fin (n j))) :
    let K := ∏ j, (n j).factorial
    let b := (Finset.univ.filter (fun p => T observed ≤ T p)).card
    Fintype.card (∀ j : Fin s, Equiv.Perm (Fin (n j))) = K ∧
      (1 : ℝ) / (K : ℝ) ≤ (b : ℝ) / (K : ℝ) ∧
      ((b : ℝ) / (K : ℝ) = 1 / (K : ℝ) ↔
        ∀ p, T observed ≤ T p → p = observed) := by sorry

end MindUploadValidation
