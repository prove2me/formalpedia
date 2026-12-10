-- Prove2me | Theorems.hex_a9.hex_6a.Thm_Formalism_MainNotions_PairMembershipBlocks_restLeOfG
-- name    : Formalism.MainNotions.PairMembershipBlocks.restLeOfG
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T20:41:54.471465+00:00
-- url     : https://prove2.me/theorems/a96adc68-5485-5ad4-a8b2-88384c80389c
-- title:
--   Pair Membership Blocks: rest Le Of G
-- statement:
--   The Pair Membership Blocks construction uses the rest Le Of G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/WithThModelLet.lean#L78-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/WithThModelLet.lean#L78-L103

import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
import Definitions.hex_87.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_WithThModelLet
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

theorem Formalism.MainNotions.PairMembershipBlocks.restLeOfG : RestLeOfG := by sorry
