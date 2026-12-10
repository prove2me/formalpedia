-- Prove2me | Theorems.hex_ce.hex_12.Thm_Formalism_MainNotions_PairMembershipBlocks_thStar_le
-- name    : Formalism.MainNotions.PairMembershipBlocks.thStar_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T06:34:58.253333+00:00
-- url     : https://prove2.me/theorems/ce126683-92ab-5d6e-9f0a-c6f71f64b2f1
-- title:
--   Pair Membership Blocks: th Star le
-- statement:
--   The Pair Membership Blocks construction uses the th Star le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlaneCoeffMonomial.lean#L106-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlaneCoeffMonomial.lean#L106-L114

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_e3.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffMonomial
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
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (deg : Fin n' → ℕ) (Y : ℝ) (k : ℕ) (mS : ℕ)
  {J : ℕ} (nL : ZMod J → ℕ) (K : ℕ) [NeZero K]

theorem Formalism.MainNotions.PairMembershipBlocks.thStar_le (ka ka1 : ZMod J → ℕ → Fin K → ℤ) (j : ZMod J) (u : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (h1 : (ka j (u + 1) 0 : ℝ) ≤ ka1 j (u + 1) 0 + t) (h2 : (ka j (u - 1) 0 : ℝ) ≤ ka1 j (u - 1) 0 + t) :
    thStar Fr p deg Y k mS nL K ka j u ≤ thStar Fr p deg Y k mS nL K ka1 j u + t := by sorry
