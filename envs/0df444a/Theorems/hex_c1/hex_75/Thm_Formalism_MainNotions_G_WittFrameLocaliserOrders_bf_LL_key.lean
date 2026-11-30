-- Prove2me | Theorems.hex_c1.hex_75.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_LL_key
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_LL_key
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:37:49.751909+00:00
-- url     : https://prove2.me/theorems/c1750bc6-9679-47b9-9f96-c99bf874fb48
-- title:
--   Witt Frame Localiser Orders: bf LL key
-- statement:
--   The Witt Frame Localiser Orders construction uses the bf LL key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2453-L2522
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2453-L2522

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
include hr hu hMT hstep

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_LL_key (j x : ℤ) (hx : x ∈ (bf_F TT r u J B).LLset j)
    (hc : (((bf_F TT r u J B).LLset j).filter (· ≤ x)).card ≤ r ∨
      ((bf_F TT r u J B).LLset j).card < (((bf_F TT r u J B).LLset j).filter (· ≤ x)).card + r) :
    ∃ (b : ℤ) (c : ℕ), bf_MT TT r u b ∧ Even c ∧ 1 ≤ c ∧ c ≤ 6 * r + 1 ∧ x = bf_tp TT u b c := by sorry
