-- Prove2me | Theorems.hex_b1.hex_89.Thm_Young_Hybrid_bilBound_base
-- name    : Young.Hybrid.bilBound_base
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:03.524486+00:00
-- url     : https://prove2.me/theorems/b189f081-8928-5289-8988-9bfc9355a6bd
-- title:
--   The base bound
-- statement:
--   **The base bound** (large sieve on both sides and Cauchy–Schwarz).
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `BilCalc`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/BilCalc.lean#L306-L334

import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Mathlib

open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*}
variable {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}

theorem Young.Hybrid.bilBound_base {κ : Type*} (P : Finset κ) (f : κ → ℂ) {F : ℝ} (hF0 : 0 ≤ F)
    (hF : ∀ c ∈ P, ‖f c‖ ≤ F)
    {Λ₁ : ι₁ → ℝ → κ → ℂ} {Λ₂ : ι₂ → ℝ → κ → ℂ} (hΛ₁ : ∀ j c, Continuous fun t ↦ Λ₁ j t c)
    (hΛ₂ : ∀ j c, Continuous fun t ↦ Λ₂ j t c) {D₁ D₂ : ℝ} (s₁ : SideSieve J₁ S₁ Λ₁ P D₁)
    (s₂ : SideSieve J₂ S₂ Λ₂ P D₂) :
    BilBound J₁ J₂ S₁ S₂ (fun j₁ t₁ j₂ t₂ ↦ ∑ c ∈ P, f c * (conj (Λ₁ j₁ t₁ c) * Λ₂ j₂ t₂ c))
      (F * Real.sqrt D₁ * Real.sqrt D₂) := by sorry
