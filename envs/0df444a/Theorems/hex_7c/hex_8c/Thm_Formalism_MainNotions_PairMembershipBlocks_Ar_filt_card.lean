-- Prove2me | Theorems.hex_7c.hex_8c.Thm_Formalism_MainNotions_PairMembershipBlocks_Ar_filt_card
-- name    : Formalism.MainNotions.PairMembershipBlocks.Ar.filt_card
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T05:14:16.712688+00:00
-- url     : https://prove2.me/theorems/7c8caf71-771c-534e-880f-893bdee1fab6
-- title:
--   Ar: filt card
-- statement:
--   The Ar construction uses the filt card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/OldestFar.lean#L16-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/OldestFar.lean#L16-L45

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

theorem Formalism.MainNotions.PairMembershipBlocks.Ar.filt_card (j : ℤ) (l : ℕ) (_hl : l < (Fr.LLset j).card) :
    ((Fr.LLset j).filter (· ≤ llPos Fr j l)).card ≤ l + 1 := by sorry
