-- Prove2me | Theorems.hex_5a.hex_0f.Thm_Formalism_MainNotions_PairMembershipBlocks_max_three_le_add
-- name    : Formalism.MainNotions.PairMembershipBlocks.max_three_le_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T06:39:16.383043+00:00
-- url     : https://prove2.me/theorems/5a0f9833-6c68-5741-b482-0613cf137ae7
-- title:
--   Pair Membership Blocks: max three le add
-- statement:
--   The Pair Membership Blocks construction uses the max three le add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlaneCoeffMonomial.lean#L94-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlaneCoeffMonomial.lean#L94-L99

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_e3.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffMonomial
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory

theorem Formalism.MainNotions.PairMembershipBlocks.max_three_le_add {a b c a' b' c' t : ℝ} (ha : a ≤ a' + t) (hb : b ≤ b' + t) (hc : c ≤ c' + t) :
    max a (max b c) ≤ max a' (max b' c') + t := by sorry
