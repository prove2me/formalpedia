-- Prove2me | Theorems.hex_54.hex_3c.Thm_Young_Hybrid_wsum_eq_bilForm
-- name    : Young.Hybrid.wsum_eq_bilForm
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:16.836221+00:00
-- url     : https://prove2.me/theorems/543c281b-55c6-5abb-a3e4-629435b896a0
-- title:
--   The weighted quadratic form of the side sums as a bilinear form
-- statement:
--   **The weighted quadratic form of the side sums as a bilinear form.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `SInf`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SInf.lean#L91-L110

import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Mathlib

open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*} {J₁ : Finset ι₁} {J₂ : Finset ι₂}

theorem Young.Hybrid.wsum_eq_bilForm {κ : Type*} [Countable κ] (J : Finset ι) (Λ : ι → ℝ → κ → ℂ)
    (hΛ : ∀ j c, Continuous fun t ↦ Λ j t c) (hΛ1 : ∀ j t c, ‖Λ j t c‖ ≤ 1) (w : κ → ℝ)
    (hw : ∀ c, 0 ≤ w c) (hws : Summable w) {β : ι → ℝ → ℂ} (hβ : BetaOK β) :
    ((∑' c, w c * ‖sideSum J β Λ c‖ ^ 2 : ℝ) : ℂ) =
      bilForm J J (fun j₁ t₁ j₂ t₂ ↦ ∑' c, (w c : ℂ) * (conj (Λ j₁ t₁ c) * Λ j₂ t₂ c)) β β := by sorry
