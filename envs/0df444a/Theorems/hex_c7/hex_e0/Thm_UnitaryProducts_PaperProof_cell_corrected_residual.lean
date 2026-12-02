-- Prove2me | Theorems.hex_c7.hex_e0.Thm_UnitaryProducts_PaperProof_cell_corrected_residual
-- name    : UnitaryProducts.PaperProof.cell_corrected_residual
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:35:22.866884+00:00
-- url     : https://prove2.me/theorems/c7e06d8d-f1da-590b-bf32-feaf7b9b7c15
-- title:
--   Paper Proof: cell corrected residual
-- statement:
--   Section 4, equation `eq:corrected-residual`: first split the frozen
--   commutator, then cancel the scalar cell equation against the Taylor term.
--   This identity is independent of the norm bounds of Lemma A.1.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LocalCell.lean#L66-L75
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LocalCell.lean#L66-L75

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Definitions.hex_c8.hex_1e.Def_UnitaryProducts_PaperProof_UniformDerivativeSeries
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.cell_corrected_residual {J : Set ℝ} (hJ : J.OrdConnected) (h0 : 0 ∈ J)
    {K Kd Y : ℝ → 𝕄} {Ω D : 𝕄}
    (hd : ∀ s ∈ J, HasDerivWithinAt K (Kd s) J s)
    (hc : ContinuousOn Kd J) (hK : K 0 = Ω) (hKd : Kd 0 = D)
    {τ : ℝ} (hτ : τ ∈ J)
    (hY : HasDerivAt Y (τ • D - I • (Ω * Y τ - Y τ * Ω)) τ) :
    K τ - Ω - deriv Y τ - I • (K τ * Y τ - Y τ * Ω) =
      (∫ s in (0 : ℝ)..τ, Kd s - D) - I • ((K τ - Ω) * Y τ) := by sorry
