-- Prove2me | Theorems.hex_d4.hex_c5.Thm_PositivityTheory_ThKF_Cart_im_extension
-- name    : PositivityTheory.ThKF.Cart.im_extension
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:46:04.127367+00:00
-- url     : https://prove2.me/theorems/d4c5f7cd-ae09-55ab-94ed-17b0d86c2446
-- title:
--   Cart: im extension
-- statement:
--   The Cart construction uses the im extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/CartanA.lean#L118-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/CartanA.lean#L118-L121

import Definitions.hex_86.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFrame
import Definitions.hex_c8.hex_45.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.Cart
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField F]

theorem PositivityTheory.ThKF.Cart.im_extension (hF : IsTotallyReal F) (w : InfinitePlace F) (z : w.Completion) :
    (InfinitePlace.Completion.extensionEmbedding w z).im = 0 := by sorry
