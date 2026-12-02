-- Prove2me | Theorems.hex_cd.hex_87.Thm_UnitaryProducts_PaperProof_cor_jrs_oscillation
-- name    : UnitaryProducts.PaperProof.cor_jrs_oscillation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:36:44.497557+00:00
-- url     : https://prove2.me/theorems/cd877f11-8c32-5bb8-acde-355e61bbfe7f
-- title:
--   Paper Proof: cor jrs oscillation
-- statement:
--   Example 3.7 (`cor:jrs`): the continuous bound plus two equal budgets,
--   without a variation hypothesis or an a priori number of cells.
--   Any uniform sparsity upper bound is allowed; the paper uses the exact maximum.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L353-L388
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L353-L388

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_cb.hex_53.Def_UnitaryProducts_PaperProof_OscillationFineSteps
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.cor_jrs_oscillation {H U : ℝ → 𝕄}
    (hreg : IsRegulated H 0 1) (hH : IsTimeDepHamiltonian H)
    (P Q : 𝕄) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (hU : IsEvolution (fun t ↦ H (t / (2 * C / δ))) U 0 (2 * C / δ))
    (hcont : ‖(1 - Q) * U (2 * C / δ) * P‖ ≤ C / (2 * C / δ))
    (n : ℕ) (s : ℕ → ℝ) (hs : IsCheckpointPartition n s)
    (hosc : ∀ j < n, ∀ x ∈ Ioo (s j) (s (j + 1)),
      ‖H x - H ((s j + s (j + 1)) / 2)‖ ≤ δ ^ 2 / (8 * C))
    (k σ : ℕ)
    (hsp : ∀ x ∈ Icc (0 : ℝ) 1, RowSparse σ (H x - (truncation k).2.2.1 (H x)))
    (hk : Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹ ≤ δ ^ 2 / (8 * C)) :
    let T := 2 * C / δ
    let W := midpointProductOver ((truncation k).2.2.2 H) T n s
    ‖(1 - Q) * W * P‖ ≤ C / T +
      T * (δ ^ 2 / (8 * C) + Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹) ∧
    C / T + T * (δ ^ 2 / (8 * C) + Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹) ≤
      δ / 2 + δ / 4 + δ / 4 ∧
    ‖(1 - Q) * W * P‖ ≤ δ := by sorry
