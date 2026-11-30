-- Prove2me | Theorems.hex_aa.hex_75.Thm_Formalism_MainNotions_Pf14_hypII_at
-- name    : Formalism.MainNotions.Pf14.hypII_at
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:46:13.349744+00:00
-- url     : https://prove2.me/theorems/aa755f10-435a-41ad-b7e5-ffcd59e8d6fe
-- title:
--   Pf14: hyp II at
-- statement:
--   The Pf14 construction uses the hyp II at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/GainBoundAt.lean#L441-L531
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/GainBoundAt.lean#L441-L531

import Definitions.hex_28.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_FramesOf
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_4a.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_GainBoundAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
set_option maxHeartbeats 800000

theorem Formalism.MainNotions.Pf14.hypII_at (CLa' CD Csz : ℝ) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ C : ℝ, C₁ ≤ C →
    ∀ (p n' m r : ℕ) [NeZero n'] (TT : Finset (Fin n')) (L₁ L₂ : ℕ) (de h x : ℝ)
      (lam0 : Fin n' → Fin (m + 1) → ℤ) (aT bT : Fin n' → ℤ) (a Y : ℝ) (cpp c0 Dp cStar : ℕ),
      Hyps C p n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar →
      ∀ F : Frames n' r, FramesOK TT L₁ L₂ (orbitWindowCount r de h x) (goodG' r de h x) F →
        SourceCleaning.HypII CLa' CD Csz p F (m + 1) L₁ (orbitWindowCount r de h x) (goodG' r de h x) (flatDeg lam0) ⌈a⌉₊ Y c0 0
          (cStar + 2 * r * n' * cpp) (Dp : ℝ) ∧
        cPrime n' r F.TT.card c0 0 (cStar + 2 * r * n' * cpp) = cPrime n' r TT.card c0 cpp cStar := by sorry
