-- Prove2me | Theorems.hex_50.hex_7e.Thm_UnitaryProducts_PaperProof_cell_residual_split
-- name    : UnitaryProducts.PaperProof.cell_residual_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:35:19.112182+00:00
-- url     : https://prove2.me/theorems/507e3080-f2ba-5e84-8c47-4f5c18d1f40e
-- title:
--   Paper Proof: cell residual split
-- statement:
--   The uncancelled residual decomposition precedes any choice of corrector:
--   the bracket, the Taylor remainder, and the changing-generator product.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LocalCell.lean#L51-L61
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LocalCell.lean#L51-L61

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

theorem UnitaryProducts.PaperProof.cell_residual_split {J : Set ℝ} (hJ : J.OrdConnected) (h0 : 0 ∈ J)
    {K Kd : ℝ → 𝕄} {Ω D Y Yd : 𝕄}
    (hd : ∀ s ∈ J, HasDerivWithinAt K (Kd s) J s)
    (hc : ContinuousOn Kd J) (hK : K 0 = Ω) (hKd : Kd 0 = D)
    {τ : ℝ} (hτ : τ ∈ J) :
    K τ - Ω - Yd - I • (K τ * Y - Y * Ω) =
      (τ • D - Yd - I • (Ω * Y - Y * Ω)) +
        (∫ s in (0 : ℝ)..τ, Kd s - D) - I • ((K τ - Ω) * Y) := by sorry
