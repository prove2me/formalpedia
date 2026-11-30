-- Prove2me | Theorems.hex_70.hex_67.Thm_GlobalTheory_DownLift_abstract_irreducible_of_highestWeight
-- name    : GlobalTheory.DownLift.abstract_irreducible_of_highestWeight
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:54:16.281409+00:00
-- url     : https://prove2.me/theorems/70677ec8-78b8-52bf-8581-7f2432e51c3b
-- title:
--   Down Lift: abstract irreducible of highest Weight
-- statement:
--   The Down Lift construction uses the abstract irreducible of highest Weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsIrreducibleOfAnisotropicFormHighestWeight.lean#L5-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsIrreducibleOfAnisotropicFormHighestWeight.lean#L5-L57

import Mathlib
import Definitions.hex_03.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleOfAnisotropicFormHighestWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DownLift

theorem GlobalTheory.DownLift.abstract_irreducible_of_highestWeight (V : Type) [AddCommGroup V] [Module ℂ V]
    (U : Submodule ℂ V) (hfin : FiniteDimensional ℂ U) (J : Type) (E : J → Module.End ℂ V)
    (st : J → J) (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (Hw : V → Prop)
    (hU : ∀ j, ∀ x ∈ U, E j x ∈ U) (han : ∀ x ∈ U, B x x = 0 → x = 0)
    (hadj : ∀ j x y, B (E j x) y = B x (E (st j) y)) (hst : ∀ j, st (st j) = j)
    (hex : ∀ T : Submodule ℂ V, T ≤ U → T ≠ ⊥ → (∀ j, ∀ x ∈ T, E j x ∈ T) →
      ∃ x ∈ T, x ≠ 0 ∧ Hw x)
    (hprop : ∀ x y, x ∈ U → y ∈ U → Hw x → Hw y → x ≠ 0 → ∃ c : ℂ, y = c • x)
    (S : Submodule ℂ V) (hSU : S ≤ U) (hS : S ≠ ⊥) (hSE : ∀ j, ∀ x ∈ S, E j x ∈ S) :
    S = U := by sorry
