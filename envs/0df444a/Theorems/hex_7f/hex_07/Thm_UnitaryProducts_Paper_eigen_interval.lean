-- Prove2me | Theorems.hex_7f.hex_07.Thm_UnitaryProducts_Paper_eigen_interval
-- name    : UnitaryProducts.Paper.eigen_interval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:17:44.195607+00:00
-- url     : https://prove2.me/theorems/7f0706ef-7c8d-5d7c-8117-f55787bf08a0
-- title:
--   Paper: eigen interval
-- statement:
--   Eigenvalues spread by at most $w$ lie in $[\lambda_{\min}, \lambda_{\min} + w]$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PeriodicCharacterization.lean#L119-L130
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PeriodicCharacterization.lean#L119-L130

module
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_70.hex_0d.Def_UnitaryProducts_Spectral_GapDistance
public import Mathlib.NumberTheory.ZetaValues
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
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

theorem UnitaryProducts.Paper.eigen_interval {h : 𝕄} (hh : h.IsHermitian) {w : ℝ}
    (hw : ∀ p q, |hh.eigenvalues p - hh.eigenvalues q| ≤ w) :
    ∀ i, hh.eigenvalues i ∈ Icc (sInf (Set.range hh.eigenvalues))
      (sInf (Set.range hh.eigenvalues) + w) := by sorry
