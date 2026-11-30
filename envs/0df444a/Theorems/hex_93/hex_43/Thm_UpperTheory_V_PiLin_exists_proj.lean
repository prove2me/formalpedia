-- Prove2me | Theorems.hex_93.hex_43.Thm_UpperTheory_V_PiLin_exists_proj
-- name    : UpperTheory.V.PiLin.exists_proj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:29:08.653683+00:00
-- url     : https://prove2.me/theorems/9343f6b2-c0d4-4415-b516-164225d8601e
-- title:
--   Pi Lin: exists proj
-- statement:
--   The Pi Lin construction uses the exists proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/MemIsotypicOfInjective.lean#L110-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/MemIsotypicOfInjective.lean#L110-L242

import Mathlib
import Definitions.hex_a0.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_MemIsotypicOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.PiLin

theorem UpperTheory.V.PiLin.exists_proj {R G V : Type} {J : Type 1} [AddCommGroup V] [Module ℂ V] (T : R → V →ₗ[ℂ] V) (π : G → V →ₗ[ℂ] V)
    (E : Submodule ℂ V) (hE : ∀ g, ∀ F ∈ E, π g F ∈ E) (hc : ∀ t g, ∀ F ∈ E, T t (π g F) = π g (T t F))
    (W : J → Submodule ℂ V) (χ : J → R → ℂ) (hW : ∀ j t, ∀ F ∈ W j, T t F = χ j t • F) (hsup : E = ⨆ j, W j)
    (F0 : V) (h0 : F0 ∈ E) (hne : F0 ≠ 0) :
    ∃ (j0 : J) (Y : Submodule ℂ V) (p : V →ₗ[ℂ] Y), W j0 ≠ ⊥ ∧ (∀ g, ∀ F ∈ Y, π g F ∈ Y) ∧ p F0 ≠ 0 ∧
      (∀ t, ∀ F ∈ E, p (T t F) = χ j0 t • p F) ∧ (∀ g, ∀ F ∈ E, (p (π g F) : V) = π g (p F)) ∧
      Y ≤ ⨆ j : {j // χ j = χ j0}, W j := by sorry
