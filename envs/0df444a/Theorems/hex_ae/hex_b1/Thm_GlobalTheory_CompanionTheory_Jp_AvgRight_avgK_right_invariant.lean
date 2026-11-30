-- Prove2me | Theorems.hex_ae.hex_b1.Thm_GlobalTheory_CompanionTheory_Jp_AvgRight_avgK_right_invariant
-- name    : GlobalTheory.CompanionTheory.Jp.AvgRight.avgK_right_invariant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:53:53.262666+00:00
-- url     : https://prove2.me/theorems/aeb1cbc4-8831-5baf-8694-0ca44e0c6c41
-- title:
--   Avg Right: avg K right invariant
-- statement:
--   The Avg Right construction uses the avg K right invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AverageInvariantRightTranslation.lean#L10-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AverageInvariantRightTranslation.lean#L10-L31

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_96.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageInvariantRightTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.CompanionTheory.Jp
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.AvgRight

theorem GlobalTheory.CompanionTheory.Jp.AvgRight.avgK_right_invariant : ∀ (O : Type) [CommRing O] [IsLocalRing O] (n : ℕ) (ϖ : O) (φ : GL (Ix n) O → ℂ),
    (∀ κ, ∀ γ ∈ Gam2 (n := n) ϖ, φ (κ * γ) = φ κ) → ∀ j : GL (Ix n) O,
      avgK ϖ (fun κ => φ (κ * j)) = avgK ϖ φ := by sorry
