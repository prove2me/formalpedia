-- Prove2me | Theorems.hex_d7.hex_16.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bx_Gr_add
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bx_Gr_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:34:24.193055+00:00
-- url     : https://prove2.me/theorems/d7162dd7-d4d3-5c9e-8d9b-83e6b62d43d2
-- title:
--   Witt Frame Localiser Orders: bx Gr add
-- statement:
--   The Witt Frame Localiser Orders construction uses the bx Gr add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3955-L3959
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3955-L3959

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
variable {O : Type} [CommRing O] [IsDomain O] {n' k : ℕ}
variable {w : O} {r : ℕ}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bx_Gr_add {P Q : MvPolynomial (TV n' k) (KK O)} (hP : bx_Gr w r P) (hQ : bx_Gr w r Q) : bx_Gr w r (P + Q) := by sorry
