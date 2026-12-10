-- Prove2me | Theorems.hex_84.hex_0d.Thm_Formalism_MainNotions_PairMembershipBlocks_twoPow_pos
-- name    : Formalism.MainNotions.PairMembershipBlocks.twoPow_pos
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T09:44:18.838251+00:00
-- url     : https://prove2.me/theorems/840df2ab-4f85-5eac-b4ed-56b8fab2845f
-- title:
--   Pair Membership Blocks: two Pow pos
-- statement:
--   The Pair Membership Blocks construction uses the two Pow pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/XXgZeroP.lean#L15-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/XXgZeroP.lean#L15-L15

import Definitions.hex_03.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TouchCOfMem
import Definitions.hex_20.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_XXgZeroP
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
open Formalism.MainNotions.TestSideWords.TwistedFiltration.G2
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J]
  [NeZero r] (Dt : SignedChainData p O r J)

theorem Formalism.MainNotions.PairMembershipBlocks.twoPow_pos (j : ZMod J) (m : Fin r) : 0 < Dt.P j m := by sorry
