-- Prove2me | Theorems.hex_4f.hex_cd.Thm_Formalism_MainNotions_PairMembershipBlocks_sum_ite_mem
-- name    : Formalism.MainNotions.PairMembershipBlocks.sum_ite_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T20:45:50.812661+00:00
-- url     : https://prove2.me/theorems/4fcdb76e-e990-506d-954d-fcb7b983a1cf
-- title:
--   Pair Membership Blocks: sum ite mem
-- statement:
--   The Pair Membership Blocks construction uses the sum ite mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/WBound.lean#L12-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/WBound.lean#L12-L25

import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
import Definitions.hex_8e.hex_b7.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_WBound
import Theorems.hex_54.hex_a4.Thm_Formalism_MainNotions_G_Joints_HomD_sum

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

theorem Formalism.MainNotions.PairMembershipBlocks.sum_ite_mem {α β : Type*} [DecidableEq α] (f : β → α) (T : Finset α) (l : List β) :
    (l.map fun z => if f z ∈ T then (2 : ℝ) else 0).sum =
      2 * ∑ s ∈ T, ((l.filter fun z => f z = s).length : ℝ) := by sorry
