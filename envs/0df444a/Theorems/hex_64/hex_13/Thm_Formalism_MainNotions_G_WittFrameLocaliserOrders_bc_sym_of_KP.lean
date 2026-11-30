-- Prove2me | Theorems.hex_64.hex_13.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_sym_of_KP
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_sym_of_KP
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:34:24.173383+00:00
-- url     : https://prove2.me/theorems/6413ffba-4be5-534a-80ca-32d25317193b
-- title:
--   Witt Frame Localiser Orders: bc sym of KP
-- statement:
--   The Witt Frame Localiser Orders construction uses the bc sym of KP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4313-L4328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4313-L4328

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
  (w : O) (Fr : Frames n' r) (Q : ℕ) (g : Matrix (Fin k) (Fin k) (WF p n'))
local notation "PP" => MvPolynomial (TV n' k) (KK O)
variable (hrk : r ≤ k) (c' o mu la L : ℕ)

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_sym_of_KP (mu' la' i' : ℕ) {A H : PP} {s : ℕ} (hA : bc_KP w Fr Q g A s) (hH : bc_IT Fr H) :
    ∃ τ' : Term n' k O, τ'.Valid p n' w n' r Q g ∧ τ'.InTops Fr ∧ τ'.level = i' + s ∧
      τ'.sym p n' w Fr hrk g c' mu' la' = C (algebraMap O (KK O) (w ^ i')) * A *
        (subst p n' O w n' r g (R0 p n' O Fr g)) ^ c' *
        (∏ j ∈ Finset.range Fr.J, (subst p n' O w n' r g (Del p n' O Fr g j)) ^ la') *
        subst p n' O w n' r g (DtopProd p n' O Fr hrk g mu') * H := by sorry
