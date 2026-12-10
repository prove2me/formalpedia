-- Prove2me | Theorems.hex_50.hex_72.Thm_Formalism_MainNotions_Proposition5Numerics_slack_bound_joint
-- name    : Formalism.MainNotions.Proposition5Numerics.slack_bound_joint
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T19:09:25.216398+00:00
-- url     : https://prove2.me/theorems/507263d7-9eec-532c-b656-444e5fd663cf
-- title:
--   Proposition5 Numerics: slack bound joint
-- statement:
--   The Proposition5 Numerics construction uses the slack bound joint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/SlackBoundJoint.lean#L236-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/SlackBoundJoint.lean#L236-L327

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

theorem Formalism.MainNotions.Proposition5Numerics.slack_bound_joint (hF : FramesOK TT L₁ L₂ N₁ G' Fr) (hr : 2 ≤ r) (hp : 3 ≤ p) (hL : L₁ ≤ L₂) (deg : Fin n' → ℕ) (Y : ℝ)
    (k mS : ℕ) (K : ℕ) [NeZero K] (Dt : SignedChainData p O r J) (dPl : TL J Dt.nL r → ℕ) (ka : ZMod J → ℕ → Fin K → ℤ)
    (hT : Tied Fr p deg Y k mS K Dt dPl ka) (cPr : ℝ) (hc : Dt.c = cPr) (hc0 : 0 ≤ cPr)
    (hsl : ∀ j (i : Fin (Dt.nch j)), Dt.sl j i = 3 / 8 * slU Fr p deg Y k Dt.nL j i.val)
    (a : ℝ) (ha : 0 ≤ a) (hdeg : ∀ s ∈ Fr.TT, a ≤ (deg s : ℝ))
    (hd : ∀ x, (lowP Fr p x : ℝ) * (Dt.d x : ℝ) ≤ 2 * a)
    (hII5 : ∀ (Dd : ℕ) (Qj dj B : ℝ), (p : ℝ) ^ Dd ≤ Formalism.CountingSumsFrames.QII p G' → 1 ≤ Qj → Qj ≤ Formalism.CountingSumsFrames.QII p G' →
      dj ≤ 3 * a * (p : ℝ) ^ (-(Dd : ℤ) - L₁ - 1) → a / ((p : ℝ) ^ Dd * Qj) ≤ B →
      r * dj / Qj ≤ 3 * r * (p : ℝ) ^ (-(L₁ : ℤ) - 1) * B ∧
        3 * r * (p : ℝ) ^ (-(L₁ : ℤ) - 1) * B ≤ Formalism.CountingSumsFrames.slII Y k B / 8)
    (hII0 : ∀ B : ℝ, a / Formalism.CountingSumsFrames.QII p G' ≤ B → 100 * (r : ℝ) ^ 2 * cPr ≤ Formalism.CountingSumsFrames.slII Y k B) :
    Dt.Hyp 26 := by sorry
