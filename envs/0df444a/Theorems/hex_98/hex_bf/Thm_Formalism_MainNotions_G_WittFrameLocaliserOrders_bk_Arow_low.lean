-- Prove2me | Theorems.hex_98.hex_bf.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bk_Arow_low
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bk_Arow_low
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:50:40.877276+00:00
-- url     : https://prove2.me/theorems/98bfe80c-a8a9-4af9-a1ff-e083abae69b0
-- title:
--   Witt Frame Localiser Orders: bk Arow low
-- statement:
--   The Witt Frame Localiser Orders construction uses the bk Arow low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3854-L3864
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3854-L3864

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
variable {p n' : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF p n') O] {k r : ℕ}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bk_Arow_low (Fr : Frames n' r) (s : ℤ) (l : ℕ) : s - (r : ℤ) * n' ≤ Arow Fr s l := by sorry
