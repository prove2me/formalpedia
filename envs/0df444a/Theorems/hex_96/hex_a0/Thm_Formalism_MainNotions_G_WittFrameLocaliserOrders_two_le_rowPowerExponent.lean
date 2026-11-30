-- Prove2me | Theorems.hex_96.hex_a0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_two_le_rowPowerExponent
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.two_le_rowPowerExponent
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:48:17.244634+00:00
-- url     : https://prove2.me/theorems/96a0920c-1c21-4d64-9fcf-5a96293289fa
-- title:
--   Witt Frame Localiser Orders: two le row Power Exponent
-- statement:
--   The Witt Frame Localiser Orders construction uses the two le row Power Exponent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3146-L3151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3146-L3151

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.two_le_rowPowerExponent (hp : 2 ≤ p) (Fr : Frames n' r) (s : ℤ) (l : ℕ) (h : Arow Fr s l < s) : 2 ≤ rowPowerExponent p Fr s l := by sorry
