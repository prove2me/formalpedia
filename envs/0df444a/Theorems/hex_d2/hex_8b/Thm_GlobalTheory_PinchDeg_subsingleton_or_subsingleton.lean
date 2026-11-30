-- Prove2me | Theorems.hex_d2.hex_8b.Thm_GlobalTheory_PinchDeg_subsingleton_or_subsingleton
-- name    : GlobalTheory.PinchDeg.subsingleton_or_subsingleton
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:18:07.77269+00:00
-- url     : https://prove2.me/theorems/d28bcbf3-1e6b-4afa-b50a-82dae871e8c2
-- title:
--   Pinch Deg: subsingleton or subsingleton
-- statement:
--   The Pinch Deg construction uses the subsingleton or subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlueFlatOverPullbackOfSubsingleton.lean#L16-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlueFlatOverPullbackOfSubsingleton.lean#L16-L40

import Mathlib
import Definitions.hex_e3.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueFlatOverPullbackOfSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PinchDeg

theorem GlobalTheory.PinchDeg.subsingleton_or_subsingleton {P R₁ R₂ R₀ : CommRingCat.{0}} {f₁ : P ⟶ R₁} {f₂ : P ⟶ R₂}
    {g₁ : R₁ ⟶ R₀} {g₂ : R₂ ⟶ R₀} (hP : IsPullback f₁ f₂ g₁ g₂) [Subsingleton R₀]
    [IsLocalRing P] : Subsingleton R₁ ∨ Subsingleton R₂ := by sorry
