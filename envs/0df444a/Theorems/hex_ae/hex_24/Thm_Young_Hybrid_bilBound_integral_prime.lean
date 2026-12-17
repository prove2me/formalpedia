-- Prove2me | Theorems.hex_ae.hex_24.Thm_Young_Hybrid_bilBound_integral_prime
-- name    : Young.Hybrid.bilBound_integral_prime
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:23.504517+00:00
-- url     : https://prove2.me/theorems/ae24035e-2e1b-5b35-8d8f-c911cb1d39d5
-- title:
--   Integral layer (bilBound_integral_prime)
-- statement:
--   **Integral layer**, with the hypotheses only on $J_1 \times  J_2$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `BilCalc`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/BilCalc.lean#L412-L440

import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Mathlib

open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*}
variable {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}

theorem Young.Hybrid.bilBound_integral_prime (Ky : ℝ → ι₁ → ℝ → ι₂ → ℝ → ℂ) {K : ι₁ → ℝ → ι₂ → ℝ → ℂ}
    (hK : ∀ j₁ ∈ J₁, ∀ t₁, ∀ j₂ ∈ J₂, ∀ t₂, K j₁ t₁ j₂ t₂ = ∫ y, Ky y j₁ t₁ j₂ t₂)
    (hc : ∀ j₁ ∈ J₁, ∀ j₂ ∈ J₂, Continuous fun p : ℝ × ℝ × ℝ ↦ Ky p.1 j₁ p.2.1 j₂ p.2.2)
    {G : ℝ → ℝ} (hG : Integrable G)
    (hb : ∀ y, ∀ j₁ ∈ J₁, ∀ t₁, ∀ j₂ ∈ J₂, ∀ t₂, ‖Ky y j₁ t₁ j₂ t₂‖ ≤ G y) {B : ℝ → ℝ}
    (hB : Integrable B) (h : ∀ y, BilBound J₁ J₂ S₁ S₂ (Ky y) (B y)) :
    BilBound J₁ J₂ S₁ S₂ K (∫ y, B y) := by sorry
