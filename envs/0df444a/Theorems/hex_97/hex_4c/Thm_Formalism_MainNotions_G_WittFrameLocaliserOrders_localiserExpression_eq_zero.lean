-- Prove2me | Theorems.hex_97.hex_4c.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_localiserExpression_eq_zero
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.localiserExpression_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:56:31.083566+00:00
-- url     : https://prove2.me/theorems/974cd593-bde3-5be6-9bb2-b8a987b2e1dd
-- title:
--   Witt Frame Localiser Orders: localiser Expression eq zero
-- statement:
--   The Witt Frame Localiser Orders construction uses the localiser Expression eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L376-L398
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L376-L398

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.localiserExpression_eq_zero {A : Type} [CommRing A] [IsDomain A] {r k : ℕ} (hrk : r ≤ k) (x : ℕ → Fin r → Fin k → A)
    (e : ℕ → Fin r → ℕ) (Q : ℕ → ℕ) (J : ℕ) (hQ : ∀ j, Even (Q j - 1))
    (h : entrywisePowerMinor (x 0) (e 0) (Fin.castLE hrk) * ∏ I : Formalism.CountingSumsFrames.IIdx r k,
      (∏ j ∈ Finset.range J, entrywisePowerMinor (x j) (e j) (Fin.castLE hrk) ^ (Q j - 1) -
        ∏ j ∈ Finset.range J, entrywisePowerMinor (x j) (e j) (Formalism.CountingSumsFrames.swapCol r k hrk I.1 I.2.1) ^ (Q j - 1)) = 0) :
    localiserExpression x e Q J = 0 := by sorry
