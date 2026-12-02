-- Prove2me | Theorems.hex_52.hex_1f.Thm_UnitaryProducts_Paper_UnitStepsProse_corrector_eigenbasis_derivative
-- name    : UnitaryProducts.Paper.UnitStepsProse.corrector_eigenbasis_derivative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:21:39.425473+00:00
-- url     : https://prove2.me/theorems/521f7013-da93-5b4e-bf73-c04d47091b6d
-- title:
--   Unit Steps Prose: corrector eigenbasis derivative
-- statement:
--   Conjugating the corrector equation gives the scalar equation for each entry.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PeriodicCharacterization.lean#L214-L234
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PeriodicCharacterization.lean#L214-L234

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
open UnitaryProducts.Paper.UnitStepsProse

theorem UnitaryProducts.Paper.UnitStepsProse.corrector_eigenbasis_derivative (Ω : 𝕄) (hΩ : Ω.IsHermitian) (D : 𝕄)
    {Z : ℝ → 𝕄} {t : ℝ}
    (hZ : HasDerivAt Z (t • D - I • (Ω * Z t - Z t * Ω)) t) (p q : Fin d) :
    let U : 𝕄 := hΩ.eigenvectorUnitary
    let E := ((entryCLM p q).comp
      (ContinuousLinearMap.mulLeftRight ℂ 𝕄 (star U) U)).restrictScalars ℝ
    HasDerivAt (fun s ↦ E (Z s))
      ((t : ℂ) * E D - I * (hΩ.eigenvalues p - hΩ.eigenvalues q : ℝ) * E (Z t)) t := by sorry
