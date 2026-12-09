-- Prove2me | Theorems.hex_a8.hex_46.Thm_Formalism_MainNotions_Proposition5Numerics_llPos_surj
-- name    : Formalism.MainNotions.Proposition5Numerics.llPos_surj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:12:29.790724+00:00
-- url     : https://prove2.me/theorems/a846bd00-e72b-5572-820f-287ac56a7fd2
-- title:
--   Proposition5 Numerics: ll Pos surj
-- statement:
--   The Proposition5 Numerics construction uses the ll Pos surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PosTLSurj.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PosTLSurj.lean#L14-L19

import Definitions.hex_b6.hex_01.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundReal
import Definitions.hex_46.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosTLSurj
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
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r) {L₁ N₁ : ℕ} {J : ℕ} [NeZero J] {nL : ZMod J → ℕ}

theorem Formalism.MainNotions.Proposition5Numerics.llPos_surj (j y : ℤ) (hy : y ∈ Fr.LLset j) : ∃ l, l < (Fr.LLset j).card ∧ llPos Fr j l = y := by sorry
