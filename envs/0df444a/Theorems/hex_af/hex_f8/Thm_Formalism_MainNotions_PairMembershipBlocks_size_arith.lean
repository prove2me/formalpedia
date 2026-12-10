-- Prove2me | Theorems.hex_af.hex_f8.Thm_Formalism_MainNotions_PairMembershipBlocks_size_arith
-- name    : Formalism.MainNotions.PairMembershipBlocks.size_arith
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T20:41:47.985584+00:00
-- url     : https://prove2.me/theorems/aff88f26-16a5-5c39-bace-d3dcbbe09197
-- title:
--   Pair Membership Blocks: size arith
-- statement:
--   The Pair Membership Blocks construction uses the size arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/WBound.lean#L120-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/WBound.lean#L120-L137

import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
import Definitions.hex_8e.hex_b7.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_WBound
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders

theorem Formalism.MainNotions.PairMembershipBlocks.size_arith (C k r N Q cS c0 e Y N1 : ℝ) (hC : 16 ≤ C) (hk : 1 ≤ k) (hr : 1 ≤ r) (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (hcS : 0 ≤ cS) (hc0 : 0 ≤ c0) (he : 0 ≤ e) (hY : 0 ≤ Y) (hN1 : 0 ≤ N1) (hN1' : N1 ≤ r * N) :
    16 * N1 * c0 * (Y * k ^ 2) * Q ≤ C * k ^ 3 * r ^ 2 * N * Q ^ 5 * (cS + (r * N * c0 + e)) * Y := by sorry
