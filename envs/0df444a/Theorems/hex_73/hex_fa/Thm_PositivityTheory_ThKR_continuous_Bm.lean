-- Prove2me | Theorems.hex_73.hex_fa.Thm_PositivityTheory_ThKR_continuous_Bm
-- name    : PositivityTheory.ThKR.continuous_Bm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T22:46:29.035237+00:00
-- url     : https://prove2.me/theorems/73faacde-5d22-5a6b-97b1-457cc08d0bf2
-- title:
--   Th KR: continuous Bm
-- statement:
--   The Th KR construction uses the continuous Bm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelAbs.lean#L217-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelAbs.lean#L217-L220

import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_9c.hex_63.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LeHeightOfIsTorusElt
import Definitions.hex_69.hex_fc.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelAbs
import Theorems.hex_27.hex_b7.Thm_P2M_PositivityTheory_ThKEst_Sieg_rId_zero__7cc54c556a5a
import Theorems.hex_e8.hex_be.Thm_PositivityTheory_ThKEst_Sieg_rId_add
import Theorems.hex_b8.hex_a0.Thm_PositivityTheory_ThKEst_Sieg_rId_inf
import Theorems.hex_e7.hex_e4.Thm_PositivityTheory_ThKEst_Sieg_rId_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.AdelicU GlobalTheory.SiegelSet
open Formalism.UG (cT)
open PositivityTheory.ThKEst (rId)
open PositivityTheory.ThKEst.Sieg (rId_add rId_zero' rId_snd rId_inf)
open PositivityTheory PositivityTheory.ThKR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}

theorem PositivityTheory.ThKR.continuous_Bm : Continuous (Bm σ J X Y) := by sorry
