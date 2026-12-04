-- Prove2me | Theorems.hex_86.hex_23.Thm_PositivityTheory_ThKEst_exists_common
-- name    : PositivityTheory.ThKEst.exists_common
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:40:33.871159+00:00
-- url     : https://prove2.me/theorems/86233e8d-8eec-5793-a206-d3b5acdfc26f
-- title:
--   Th KEst: exists common
-- statement:
--   The Th KEst construction uses the exists common property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/ThickFrames.lean#L95-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/ThickFrames.lean#L95-L107

import Definitions.hex_02.hex_42.Def_Development_WeilBound_ThetaLifts_FrameEstimates_HodgeTateFromSandwich
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_f3.hex_6f.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThickFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W}
  {r s r' s' : ℕ}

theorem PositivityTheory.ThKEst.exists_common {G ι : Type} [Fintype ι] (w : G → ℝ) (hw : ∀ g, 1 ≤ w g) {Y : Type} (π : Y → G) (a : ι → Y → ℝ)
    (ha : ∀ i, ∃ (C : ℝ) (k : ℕ), ∀ y, a i y ≤ C * w (π y) ^ k) : ∃ (C : ℝ) (k : ℕ), ∀ y, ∑ i, a i y ≤ C * w (π y) ^ k := by sorry
