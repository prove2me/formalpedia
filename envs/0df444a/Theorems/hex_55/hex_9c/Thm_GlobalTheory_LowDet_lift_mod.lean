-- Prove2me | Theorems.hex_55.hex_9c.Thm_GlobalTheory_LowDet_lift_mod
-- name    : GlobalTheory.LowDet.lift_mod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:54:38.774109+00:00
-- url     : https://prove2.me/theorems/559c39bb-4c6d-5d37-9611-36251cc6efa7
-- title:
--   Low Det: lift mod
-- statement:
--   The Low Det construction uses the lift mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetNeZeroOfLowestFormNeZeroPresentation.lean#L118-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetNeZeroOfLowestFormNeZeroPresentation.lean#L118-L137

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_71.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetMemSpanAdjugate
import Definitions.hex_75.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetNeZeroOfLowestFormNeZeroPresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.NewPrime
open GlobalTheory GlobalTheory.LowDet
variable {A B m n : Type} [CommRing A] [CommRing B] [Fintype m] [Fintype n] (π : B →+* A) (x y : B)
  (hπ : Function.Surjective π) (hker : ∀ b, π b = 0 → b ∈ Ideal.span {x, y}) (G : Matrix m n B) (P : Matrix n n B)
include hπ hker

theorem GlobalTheory.LowDet.lift_mod (v : n → B) (w₀ : m → A) (h : π ∘ v - w₀ ᵥ* G.map π ∈ what₂ (P.map π)) :
    ∃ w z p q, π ∘ w = w₀ ∧ v = w ᵥ* G + z ᵥ* P + (x • p + y • q) := by sorry
