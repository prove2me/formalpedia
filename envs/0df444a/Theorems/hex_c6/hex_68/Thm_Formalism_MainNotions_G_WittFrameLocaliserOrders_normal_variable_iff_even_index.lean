-- Prove2me | Theorems.hex_c6.hex_68.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_normal_variable_iff_even_index
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.normal_variable_iff_even_index
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:46:13.183466+00:00
-- url     : https://prove2.me/theorems/c66871c1-6215-4ba9-ac85-c2c46a450233
-- title:
--   Witt Frame Localiser Orders: normal variable iff even index
-- statement:
--   The Witt Frame Localiser Orders construction uses the normal variable iff even index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3132-L3134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3132-L3134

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.normal_variable_iff_even_index {s' : Fin n'} (hE : Even s'.val) (c : Fin k) : IsNormal r ((s', c) : TV n' k) ↔ r ≤ c.val := by sorry
