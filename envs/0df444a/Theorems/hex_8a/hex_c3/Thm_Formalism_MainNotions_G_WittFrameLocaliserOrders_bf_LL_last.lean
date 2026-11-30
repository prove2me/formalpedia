-- Prove2me | Theorems.hex_8a.hex_c3.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_LL_last
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_LL_last
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:54:49.799026+00:00
-- url     : https://prove2.me/theorems/8ac39108-fab6-59c9-b84a-af4ddbc94d34
-- title:
--   Witt Frame Localiser Orders: bf LL last
-- statement:
--   The Witt Frame Localiser Orders construction uses the bf LL last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2438-L2449
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2438-L2449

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
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {n' : ℕ} [NeZero n'] (TT : Finset (Fin n')) (r u : ℕ)
variable {TT r u} {J : ℕ} {B : ℤ → ℤ} (hr : 2 ≤ r) (hu : 1 ≤ u) (hMT : ∀ j, bf_MT TT r u (B j))
  (hstep : ∀ j, B j + ((6 * r + 1 : ℕ) : ℤ) * u ≤ B (j + 1))
include hr hMT hstep

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_LL_last (j : ℤ) {k : ℕ} (hk : k < r) :
    bf_tp TT u (B j) (2 + 2 * k) ∈ (bf_F TT r u J B).LLset j := by sorry
