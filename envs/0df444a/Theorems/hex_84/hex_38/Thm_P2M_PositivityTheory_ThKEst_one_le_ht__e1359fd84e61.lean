-- Prove2me | Theorems.hex_84.hex_38.Thm_P2M_PositivityTheory_ThKEst_one_le_ht__e1359fd84e61
-- name    : P2M_PositivityTheory_ThKEst_one_le_ht__e1359fd84e61
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:47:11.859199+00:00
-- url     : https://prove2.me/theorems/843839ce-99ba-5e1b-a748-5fcbf97a8516
-- title:
--   P2 M Positivity Theory Th KEst one le ht  e1359fd84e61: P2 M Positivity Theory Th KEst one le ht  e1359fd84e61
-- statement:
--   The P2 M Positivity Theory Th KEst one le ht  e1359fd84e61 construction uses the P2 M Positivity Theory Th KEst one le ht  e1359fd84e61 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/ThickFrames.lean#L109-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/ThickFrames.lean#L109-L110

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

theorem P2M_PositivityTheory_ThKEst_one_le_ht__e1359fd84e61 {J : Matrix (Fin n) (Fin n) E} (g : UA σ J) : (1 : ℝ) ≤ ht g := by sorry

alias «PositivityTheory».«ThKEst».«one_le_ht'» := P2M_PositivityTheory_ThKEst_one_le_ht__e1359fd84e61
