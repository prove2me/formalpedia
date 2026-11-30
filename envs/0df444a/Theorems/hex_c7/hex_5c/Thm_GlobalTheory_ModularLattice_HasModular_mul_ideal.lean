-- Prove2me | Theorems.hex_c7.hex_5c.Thm_GlobalTheory_ModularLattice_HasModular_mul_ideal
-- name    : GlobalTheory.ModularLattice.HasModular.mul_ideal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:46:56.451506+00:00
-- url     : https://prove2.me/theorems/c75c9e59-1a8a-5042-997c-9c560f42b1b9
-- title:
--   Has Modular: mul ideal
-- statement:
--   The Has Modular construction uses the mul ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L468-L529
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L468-L529

import Mathlib
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvolEqOfFixed
import Definitions.hex_e5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.ModularLattice
variable {E : Type} [Field E] [NumberField E]
variable {d : ℕ}
variable {σ : E →+* E} {h : (Fin d → E) → (Fin d → E) → E}

theorem GlobalTheory.ModularLattice.HasModular.mul_ideal (hσ : ∀ x, σ (σ x) = x) (hadd : ∀ y x x', h y (x + x') = h y x + h y x')
    (hsm : ∀ y (a : E) x, h y (a • x) = a * h y x) (hsy : ∀ x y, h y x = σ (h x y)) (hd : Even d)
    (hun : ∀ p : Ideal (𝓞 E), p.IsMaximal → ∃ θ, conjO σ θ - θ ∉ p) (I : Ideal (𝓞 E)) :
    I ≠ ⊥ → (∀ o ∈ I, conjO σ o ∈ I) → ∀ A : FractionalIdeal (𝓞 E)⁰ E, A ≠ 0 → (∀ z ∈ A, σ z ∈ A) →
      HasModular h A → HasModular h (A * (I : FractionalIdeal (𝓞 E)⁰ E)) := by sorry
