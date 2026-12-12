-- Prove2me | Theorems.hex_56.hex_8d.Thm_Formalism_MainNotions_PairMembershipBlocks_oldest_pred
-- name    : Formalism.MainNotions.PairMembershipBlocks.oldest_pred
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:37:13.10273+00:00
-- url     : https://prove2.me/theorems/568daa17-2764-5e81-a927-24f1e79cb32a
-- title:
--   Pair Membership Blocks: oldest pred
-- statement:
--   The Pair Membership Blocks construction uses the oldest pred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/ValSCongrSupp.lean#L132-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/ValSCongrSupp.lean#L132-L147

import Definitions.hex_d8.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffOneTTens
import Definitions.hex_ce.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ThresholdGeOddPosition
import Definitions.hex_cd.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ValSCongrSupp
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.PairMembershipBlocks.oldest_pred (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) (j : ℤ) (u : ℕ) (h1 : 1 ≤ u) (hu : u < (Fr.LLset j).card + r)
    (hodd : ¬ Even (posU Fr (Fr.LLset j).card j (u - 1))) :
    Fr.oldest j (posU Fr (Fr.LLset j).card j (u - 1)) = Fr.oldest j (posU Fr (Fr.LLset j).card j u) := by sorry
