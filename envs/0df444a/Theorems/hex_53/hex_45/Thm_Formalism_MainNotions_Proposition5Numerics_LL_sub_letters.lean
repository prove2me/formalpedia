-- Prove2me | Theorems.hex_53.hex_45.Thm_Formalism_MainNotions_Proposition5Numerics_LL_sub_letters
-- name    : Formalism.MainNotions.Proposition5Numerics.LL_sub_letters
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T18:47:13.379874+00:00
-- url     : https://prove2.me/theorems/534561f4-8ac8-5773-a8fb-d36af2b0b999
-- title:
--   Proposition5 Numerics: LL sub letters
-- statement:
--   The Proposition5 Numerics construction uses the LL sub letters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/SlackBoundJoint.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/SlackBoundJoint.lean#L16-L27

import Definitions.hex_b6.hex_01.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundReal
import Definitions.hex_8a.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundJoint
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {TT : Finset (Fin n')} {L₁ L₂ N₁ G' : ℕ}

theorem Formalism.MainNotions.Proposition5Numerics.LL_sub_letters (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) (j y : ℤ) (hy : y ∈ Fr.LLset j) :
    y ∈ Fr.letters j ∧ ¬ Fr.IsW j y := by sorry
