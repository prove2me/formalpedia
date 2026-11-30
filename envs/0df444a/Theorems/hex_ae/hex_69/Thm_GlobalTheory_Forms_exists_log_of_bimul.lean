-- Prove2me | Theorems.hex_ae.hex_69.Thm_GlobalTheory_Forms_exists_log_of_bimul
-- name    : GlobalTheory.Forms.exists_log_of_bimul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:14:04.665249+00:00
-- url     : https://prove2.me/theorems/ae6962fe-08c0-5fb3-bafb-569f8f064748
-- title:
--   Forms: exists log of bimul
-- statement:
--   The Forms construction uses the exists log of bimul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteRootsOfBimul.lean#L275-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteRootsOfBimul.lean#L275-L285

import Mathlib
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Forms
variable {O : Type*} [CommRing O] [StarRing O] {X : Type*} [AddCommGroup X] [Module O X]

theorem GlobalTheory.Forms.exists_log_of_bimul {w : O} (hw : w + star w = 1) [Module.Finite O X]
    [Module.Projective O X] [Module.Free ℤ O] (t : X → X → ℂˣ)
    (h₂ : ∀ y x x', t y (x + x') = t y x * t y x') (hs : ∀ y x, t y x = t x y)
    (hb : ∀ (a : O) y x, t (a • y) x = t y (star a • x)) :
    ∃ T : X →ₗ[ℤ] X →ₗ[ℤ] ℂ, (∀ y x, T y x = T x y) ∧
      (∀ (a : O) y x, T (a • y) x = T y (star a • x)) ∧
      ∀ y x, (t y x : ℂ) = Complex.exp (2 * Real.pi * Complex.I * T y x) := by sorry
