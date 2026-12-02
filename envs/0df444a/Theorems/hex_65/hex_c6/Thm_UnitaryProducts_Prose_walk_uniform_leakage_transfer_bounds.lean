-- Prove2me | Theorems.hex_65.hex_c6.Thm_UnitaryProducts_Prose_walk_uniform_leakage_transfer_bounds
-- name    : UnitaryProducts.Prose.walk_uniform_leakage_transfer_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:36:05.592332+00:00
-- url     : https://prove2.me/theorems/65c644c6-7aa3-5c18-85e1-2d58909a3faf
-- title:
--   Prose: walk uniform leakage transfer bounds
-- statement:
--   Section 4.3: the endpoint-sensitive walk comparison transfers leakage in
--   both directions when the endpoint projectors commute with the logarithms.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitTransfer.lean#L52-L86
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitTransfer.lean#L52-L86

module
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_5d.hex_ce.Def_UnitaryProducts_PaperProof_UnifiedProducts
public import Definitions.hex_07.hex_32.Def_UnitaryProducts_PaperProof_CanonicalCell
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_5a.hex_ac.Def_UnitaryProducts_Walks_WalkScalarCut
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.ContinuousMap.Units
public import Definitions.hex_ac.hex_98.Def_UnitaryProducts_Prose_WalkComparisonJRS
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_1a.hex_06.Def_UnitaryProducts_PaperProof_ThmTransfer
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_fe.hex_cf.Def_UnitaryProducts_Prose_UnitTransfer
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.walk_uniform_leakage_transfer_bounds [NeZero d] (a : ℝ → ℝ) (θ : ℝ)
    (hθ : 0 < θ) (W : ℝ → 𝕄)
    (ha : ContinuousOn a (Icc (0 : ℝ) 1)) (hunit : (walk W 1).1)
    (harc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (W s),
      ∃ α ∈ Icc (a s) (a s + (2 * π - θ)), z = Complex.exp (-I * (α : ℂ)))
    (hc : ContDiffOn ℝ 2 W (Icc (0 : ℝ) 1))
    (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hlog : ∀ s ∈ Icc (0 : ℝ) 1, evol (H s) 1 = W s)
    (hwindow : ∀ s (hs : s ∈ Icc (0 : ℝ) 1),
      ∀ i, (hH s hs).eigenvalues i ∈ Icc (a s) (a s + (2 * π - θ))) :
    let w := 2 * π - θ
    let Wd := derivWithin W (Icc (0 : ℝ) 1)
    let Wdd := derivWithin Wd (Icc (0 : ℝ) 1)
    let c₀ := frameBound w - frameBound (w / 2) / 2
    ∀ T : ℕ, 1 ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / T)) U 0 T →
      ∀ P Q : 𝕄, IsStarProjection P → IsStarProjection Q →
        Commute P (H 0) → Commute Q (H 1) →
        |‖(1 - Q) * (walk W T).2 * P‖ - ‖(1 - Q) * U T * P‖| ≤
          (1 / T) * (c₀ * walkLogSlope w * (‖Wd 0‖ + ‖Wd 1‖) +
            (1 / 24 + frameBound w) * walkLogSlope w * unitSupNorm Wdd +
            PaperProof.walk_square w * unitSupNorm Wd ^ 2) := by sorry
