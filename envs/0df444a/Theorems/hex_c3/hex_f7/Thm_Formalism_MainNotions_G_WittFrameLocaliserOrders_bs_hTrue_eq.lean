-- Prove2me | Theorems.hex_c3.hex_f7.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bs_hTrue_eq
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bs_hTrue_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:54:59.486649+00:00
-- url     : https://prove2.me/theorems/c3f7cb47-5520-5f29-a1ce-c15bad88db66
-- title:
--   Witt Frame Localiser Orders: bs h True eq
-- statement:
--   The Witt Frame Localiser Orders construction uses the bs h True eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1705-L1711
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1705-L1711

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
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p n' : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O] {k : ℕ}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bs_hTrue_eq (g : Matrix (Fin k) (Fin k) (WF p n')) (h : MvPolynomial (TV n' k) O) :
    hTrue p n' O n' g h = ∑ d ∈ (MvPolynomial.map (algebraMap O (KK O)) h).support,
      C (algebraMap O (KK O) (h.coeff d)) * ∏ i ∈ d.support, newCoord p n' O n' g i ^ d i := by sorry
