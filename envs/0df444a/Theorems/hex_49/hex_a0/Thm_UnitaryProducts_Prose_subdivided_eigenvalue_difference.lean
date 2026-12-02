-- Prove2me | Theorems.hex_49.hex_a0.Thm_UnitaryProducts_Prose_subdivided_eigenvalue_difference
-- name    : UnitaryProducts.Prose.subdivided_eigenvalue_difference
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:35:39.318065+00:00
-- url     : https://prove2.me/theorems/49a06e6a-c1e5-5926-9d33-d24a6bb357b5
-- title:
--   Prose: subdivided eigenvalue difference
-- statement:
--   Section 5: every eigenvalue difference of the divided Hamiltonian is an
--   original eigenvalue difference divided by the same positive integer. Eigenvalues
--   may be enumerated differently, so the matching indices are existential.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Discussion.lean#L138-L154
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Discussion.lean#L138-L154

module
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_38.hex_a0.Def_UnitaryProducts_Prose_Discussion
public import Theorems.hex_81.hex_9c.Thm_UnitaryProducts_Separation_isHermitian_real_smul

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Prose
open UnitaryProducts.Paper

theorem UnitaryProducts.Prose.subdivided_eigenvalue_difference {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    {n : ℕ} (hn : 0 < n) (p q : Fin d) :
    ∃ i j, (Separation.isHermitian_real_smul hA (n : ℝ)⁻¹).eigenvalues p -
      (Separation.isHermitian_real_smul hA (n : ℝ)⁻¹).eigenvalues q =
        (hA.eigenvalues i - hA.eigenvalues j) / n ∧
      |(Separation.isHermitian_real_smul hA (n : ℝ)⁻¹).eigenvalues p -
        (Separation.isHermitian_real_smul hA (n : ℝ)⁻¹).eigenvalues q| =
        |hA.eigenvalues i - hA.eigenvalues j| / n := by sorry
