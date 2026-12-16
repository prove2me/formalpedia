-- Prove2me | Theorems.hex_a2.hex_01.Thm_Formalism_MainNotions_PairMembershipBlocks_restN
-- name    : Formalism.MainNotions.PairMembershipBlocks.restN
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:09:08.166998+00:00
-- url     : https://prove2.me/theorems/a2016767-2f94-5e90-8754-91dd86a9b547
-- title:
--   Pair Membership Blocks: rest N
-- statement:
--   The Pair Membership Blocks construction uses the rest N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/CompDEqHomComp.lean#L17-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/CompDEqHomComp.lean#L17-L34

import Definitions.hex_55.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_LowestWeightNonposOffSet
import Definitions.hex_34.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_LevNMonomial
import Definitions.hex_48.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_MemSpanList
import Definitions.hex_95.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TypeBd
import Definitions.hex_36.hex_77.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_CompDEqHomComp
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.NormalSetCounting

theorem Formalism.MainNotions.PairMembershipBlocks.restN (D : Formalism.BasicNotions.D7) : RestN := by sorry
