-- Prove2me | Theorems.hex_cc.hex_a9.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_IT_of_supp
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_IT_of_supp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:34:25.075178+00:00
-- url     : https://prove2.me/theorems/cca9b780-996d-52ca-9470-ac855a9ebec6
-- title:
--   Witt Frame Localiser Orders: bc IT of supp
-- statement:
--   The Witt Frame Localiser Orders construction uses the bc IT of supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4469-L4472
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4469-L4472

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  (w : O) (Fr : Frames n' r)
local notation "PP" => MvPolynomial (TV n' k) (KK O)

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_IT_of_supp (h : MvPolynomial (TV n' k) O) (hh : h ∈ supported O (bc_St Fr k)) :
    bc_IT Fr (MvPolynomial.map (algebraMap O (KK O)) h) := by sorry
