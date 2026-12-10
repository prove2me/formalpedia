-- Prove2me | Theorems.hex_c5.hex_42.Thm_Formalism_MainNotions_Proposition5Numerics_dLL_le
-- name    : Formalism.MainNotions.Proposition5Numerics.dLL_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:10:06.128694+00:00
-- url     : https://prove2.me/theorems/c542594e-d195-5086-9e94-5211c1a75a7a
-- title:
--   Proposition5 Numerics: d LL le
-- statement:
--   The Proposition5 Numerics construction uses the d LL le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/SlackBoundJoint.lean#L115-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/SlackBoundJoint.lean#L115-L200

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
  {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {J : ℕ} [NeZero J]

theorem Formalism.MainNotions.Proposition5Numerics.dLL_le (hF : FramesOK TT L₁ L₂ N₁ G' Fr) (hr : 1 ≤ r) (hp : 3 ≤ p) (hL : L₁ ≤ L₂) (Dt : SignedChainData p O r J)
    (hnL : ∀ j, Dt.nL j = (Fr.LLset (segZ j)).card) (a : ℝ) (ha : 0 ≤ a)
    (hd : ∀ x, (lowP Fr p x : ℝ) * (Dt.d x : ℝ) ≤ 2 * a) (j : ZMod J) :
    (Dt.dLL j : ℝ) ≤ 3 * a * (p : ℝ) ^ (-((Fr.dist (segZ j) (Fr.fr (segZ j) 0) : ℕ) : ℤ) - L₁ - 1) := by sorry
