-- Prove2me | Theorems.hex_bb.hex_4a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_normal_variable_iff_odd_index
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.normal_variable_iff_odd_index
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T07:45:22.489749+00:00
-- url     : https://prove2.me/theorems/bb4a69ba-dd60-495f-9be3-c6bbb21f8129
-- title:
--   Witt Frame Localiser Orders: normal variable iff odd index
-- statement:
--   The Witt Frame Localiser Orders construction uses the normal variable iff odd index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3136-L3139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3136-L3139

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.normal_variable_iff_odd_index {s' : Fin n'} (hE : ¬ Even s'.val) (c : Fin k) :
    IsNormal r ((s', c) : TV n' k) ↔ c.val < r := by sorry
