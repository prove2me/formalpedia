-- Prove2me | Theorems.hex_89.hex_6d.Thm_UnitaryProducts_Paper_scaled_eigenvalue
-- name    : UnitaryProducts.Paper.scaled_eigenvalue
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:17:49.187469+00:00
-- url     : https://prove2.me/theorems/896dccd2-b708-58d5-b800-ad3afd3a2bd3
-- title:
--   Paper: scaled eigenvalue
-- statement:
--   Scaling a Hermitian matrix scales its spectrum, without choosing an ordering.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PeriodicCharacterization.lean#L133-L143
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PeriodicCharacterization.lean#L133-L143

module
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_70.hex_0d.Def_UnitaryProducts_Spectral_GapDistance
public import Mathlib.NumberTheory.ZetaValues
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Theorems.hex_81.hex_9c.Thm_UnitaryProducts_Separation_isHermitian_real_smul

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts UnitaryProducts.Paper

theorem UnitaryProducts.Paper.scaled_eigenvalue {A : 𝕄} (hA : A.IsHermitian)
    (c : ℝ) (i : Fin d) : ∃ j,
    (UnitaryProducts.Separation.isHermitian_real_smul hA c).eigenvalues i = c * hA.eigenvalues j
      := by sorry
