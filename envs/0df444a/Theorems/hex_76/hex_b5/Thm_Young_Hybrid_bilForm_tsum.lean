-- Prove2me | Theorems.hex_76.hex_b5.Thm_Young_Hybrid_bilForm_tsum
-- name    : Young.Hybrid.bilForm_tsum
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:32.889138+00:00
-- url     : https://prove2.me/theorems/76b5446e-43a3-5dae-b4bb-c4b1d0fdab9e
-- title:
--   Lemma bilForm_tsum (module SInf)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem bilForm_tsum {α : Type*} [Countable α] (Kd : α → ι₁ → ℝ → ι₂ → ℝ → ℂ)
--       {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} (hK : ∀ j₁ t₁ j₂ t₂, K j₁ t₁ j₂ t₂ = ∑' d, Kd d j₁ t₁ j₂ t₂)
--       (hc : ∀ d, KCont (Kd d)) {G : α → ℝ} (hG : Summable G)
--       (hb : ∀ d j₁ t₁ j₂ t₂, ‖Kd d j₁ t₁ j₂ t₂‖ ≤ G d) {β₁ : ι₁ → ℝ → ℂ} {β₂ : ι₂ → ℝ → ℂ}
--       (h₁ : BetaOK β₁) (h₂ : BetaOK β₂) :
--       bilForm J₁ J₂ K β₁ β₂ = ∑' d, bilForm J₁ J₂ (Kd d) β₁ β₂
--   ```
--
--   It is used in the proofs of `Young.Hybrid.wsum_eq_bilForm`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `SInf`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SInf.lean#L22-L89

import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Mathlib

open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*} {J₁ : Finset ι₁} {J₂ : Finset ι₂}

theorem Young.Hybrid.bilForm_tsum {α : Type*} [Countable α] (Kd : α → ι₁ → ℝ → ι₂ → ℝ → ℂ)
    {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} (hK : ∀ j₁ t₁ j₂ t₂, K j₁ t₁ j₂ t₂ = ∑' d, Kd d j₁ t₁ j₂ t₂)
    (hc : ∀ d, KCont (Kd d)) {G : α → ℝ} (hG : Summable G)
    (hb : ∀ d j₁ t₁ j₂ t₂, ‖Kd d j₁ t₁ j₂ t₂‖ ≤ G d) {β₁ : ι₁ → ℝ → ℂ} {β₂ : ι₂ → ℝ → ℂ}
    (h₁ : BetaOK β₁) (h₂ : BetaOK β₂) :
    bilForm J₁ J₂ K β₁ β₂ = ∑' d, bilForm J₁ J₂ (Kd d) β₁ β₂ := by sorry
