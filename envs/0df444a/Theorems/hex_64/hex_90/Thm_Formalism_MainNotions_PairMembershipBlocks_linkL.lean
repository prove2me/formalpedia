-- Prove2me | Theorems.hex_64.hex_90.Thm_Formalism_MainNotions_PairMembershipBlocks_linkL
-- name    : Formalism.MainNotions.PairMembershipBlocks.linkL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T08:51:44.576587+00:00
-- url     : https://prove2.me/theorems/649063d8-43cc-5d66-a575-b857eb19f73c
-- title:
--   Pair Membership Blocks: link L
-- statement:
--   The Pair Membership Blocks construction uses the link L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/MemTSetIff.lean#L86-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/MemTSetIff.lean#L86-L182

import Definitions.hex_4e.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RestPlOf
import Definitions.hex_33.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ProdRangeZmod
import Definitions.hex_f3.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_ValGen
import Definitions.hex_e4.hex_2c.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_MemTSetIff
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.TraceSpectra
  Formalism.MainNotions.NormalSetCounting
open Formalism.MainNotions.TestSideWords.TwistedFiltration.G3 Formalism.MainNotions.TestSideWords.TwistedFiltration.G1

theorem Formalism.MainNotions.PairMembershipBlocks.linkL : LinkL := by sorry
