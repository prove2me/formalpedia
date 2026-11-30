-- Prove2me | Theorems.hex_54.hex_ce.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_entries_monotone
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.frame_entries_monotone
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:35:44.336373+00:00
-- url     : https://prove2.me/theorems/54ce0cb1-8c12-59d0-8b31-4c64d585858c
-- title:
--   Witt Frame Localiser Orders: frame entries monotone
-- statement:
--   The Witt Frame Localiser Orders construction uses the frame entries monotone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L539-L545
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L539-L545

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
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.frame_entries_monotone (hV : Fr.Valid L₁ N₁) (j : ℤ) (i : ℕ) : ∀ i' : ℕ, i ≤ i' → i' < r → Fr.fr j i ≤ Fr.fr j i' := by sorry
