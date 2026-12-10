-- Prove2me | Theorems.hex_b0.hex_00.Thm_Formalism_MainNotions_PairMembershipBlocks_restWordBound
-- name    : Formalism.MainNotions.PairMembershipBlocks.restWordBound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T20:43:13.992366+00:00
-- url     : https://prove2.me/theorems/b000f207-752a-585a-836d-f99c3b619d5a
-- title:
--   Pair Membership Blocks: rest Word Bound
-- statement:
--   The Pair Membership Blocks construction uses the rest Word Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/WBound.lean#L192-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/WBound.lean#L192-L193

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

theorem Formalism.MainNotions.PairMembershipBlocks.restWordBound (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) : RestWordBound D CLa Ck Crk Cdeg := by sorry
