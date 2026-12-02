-- Prove2me | Theorems.hex_4d.hex_81.Thm_UnitaryProducts_PaperProof_canonical_cell_residual
-- name    : UnitaryProducts.PaperProof.canonical_cell_residual
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:35:42.324167+00:00
-- url     : https://prove2.me/theorems/4d81fda7-624e-5636-9ca1-863fe76c885f
-- title:
--   Paper Proof: canonical cell residual
-- statement:
--   The Section 4 residual identity for the canonical corrector, including
--   both endpoint half-cells. It follows directly from its cell equation.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LocalCell.lean#L342-L351
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LocalCell.lean#L342-L351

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

theorem UnitaryProducts.PaperProof.canonical_cell_residual {Ω : 𝕄} (hΩ : Ω.IsHermitian) (D : 𝕄)
    (J : Set ℝ) (hJ : J.OrdConnected) (h0 : 0 ∈ J)
    (K Kd : ℝ → 𝕄)
    (hd : ∀ s ∈ J, HasDerivWithinAt K (Kd s) J s) (hc : ContinuousOn Kd J)
    (hK0 : K 0 = Ω) (hKd0 : Kd 0 = D) {τ : ℝ} (hτ : τ ∈ J) :
    let Y := (periodicCorrectorData Ω hΩ D).2.2
    K τ - Ω - deriv Y τ - I • (K τ * Y τ - Y τ * Ω) =
      (∫ s in (0 : ℝ)..τ, Kd s - D) - I • ((K τ - Ω) * Y τ) := by sorry
