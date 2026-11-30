-- Prove2me | Theorems.hex_b2.hex_43.Thm_Auto_sum_disjoint_pairs
-- name    : Auto.sum_disjoint_pairs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:11:33.655967+00:00
-- url     : https://prove2.me/theorems/b2435edf-f336-4aba-8ab4-ffd00338e913
-- title:
--   Auto: sum disjoint pairs
-- statement:
--   **Inclusion-exclusion identity.** For a symmetric form `G` with vanishing diagonal, the
--   sum of `G_{ij} G_{kl}` over quadruples with `{k,l}` disjoint from `{i,j}` equals
--   `U^2 - 4 ∑_i R_i^2 + 2 ∑_{i,j} G_{ij}^2`, where `R_i = ∑_j G_{ij}` and `U = ∑_{i,j} G_{ij}`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L576-L626
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L576-L626

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}

theorem Auto.sum_disjoint_pairs {N : ℕ} (G : Fin N → Fin N → ℝ)
    (hsymm : ∀ i j, G i j = G j i) (hdiag : ∀ i, G i i = 0) :
    (∑ i, ∑ j, G i j * ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j),
        ∑ l ∈ Finset.univ.filter (fun l ↦ l ≠ i ∧ l ≠ j), G k l)
      = (∑ i, ∑ j, G i j) ^ 2 - 4 * ∑ i, (∑ j, G i j) ^ 2
        + 2 * ∑ i, ∑ j, G i j ^ 2 := by sorry
