-- Prove2me | Theorems.hex_af.hex_9d.Thm_Formalism_MainNotions_PairMembershipBlocks_Ar_oldest_far
-- name    : Formalism.MainNotions.PairMembershipBlocks.Ar.oldest_far
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:51:56.716301+00:00
-- url     : https://prove2.me/theorems/af9d6c85-8cf6-5da9-96a6-9c4f26258a48
-- title:
--   Ar: oldest far
-- statement:
--   The Ar construction uses the oldest far property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/OldestFar.lean#L167-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/OldestFar.lean#L167-L201

import Definitions.hex_cd.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ValSCongrSupp
import Definitions.hex_10.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_OldestFar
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.PairMembershipBlocks.Ar
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.PairMembershipBlocks.Ar.oldest_far (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) (j : ℤ) (i : ℕ) (hi : i < r) :
    Fr.fr (j - 1) (r - 1) + L₁ < Fr.oldest j (Fr.fr j i) := by sorry
