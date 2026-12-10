-- Prove2me | Theorems.hex_71.hex_3a.Thm_Formalism_MainNotions_PairMembershipBlocks_rest5aPairBStep_of
-- name    : Formalism.MainNotions.PairMembershipBlocks.rest5aPairBStep_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T04:50:57.347941+00:00
-- url     : https://prove2.me/theorems/713a6d9d-232b-51e6-9f52-8c260eb1b0f4
-- title:
--   Pair Membership Blocks: rest5a Pair BStep of
-- statement:
--   The Pair Membership Blocks construction uses the rest5a Pair BStep of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlaneCoeffOneTTens.lean#L203-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlaneCoeffOneTTens.lean#L203-L279

import Definitions.hex_9d.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlanePairsOnBlocksAt
import Definitions.hex_d2.hex_17.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_SymGSupport
import Definitions.hex_90.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_JointEIntList
import Definitions.hex_d8.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffOneTTens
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

theorem Formalism.MainNotions.PairMembershipBlocks.rest5aPairBStep_of (hT : RestT) (hN : RestN) (hTh : RestTh) (hP : RestPl) (hSP : RestSP) (C CLa : ℝ)
    (hAr : RestArithStep C CLa) : PlanePairsOnBlocksAt C CLa := by sorry
