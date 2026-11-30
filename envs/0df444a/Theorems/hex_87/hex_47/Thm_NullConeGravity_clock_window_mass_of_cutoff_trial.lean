-- Prove2me | Theorems.hex_87.hex_47.Thm_NullConeGravity_clock_window_mass_of_cutoff_trial
-- name    : NullConeGravity.clock_window_mass_of_cutoff_trial
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T21:34:33.731796+00:00
-- url     : https://prove2.me/theorems/8747bddf-805a-556c-8078-f18e99c42297
-- title:
--   Clock-window admission bound from one cutoff-uniform comparison column
-- statement:
--   Let $\Omega$ be a normalized seed in a fixed-area sector of the ordered clock. Fix a resolvent parameter $L>0$ and a window endpoint $\ell\geq 0$. Suppose the real overlaps of $\Omega$ with the finite focusing-cutoff minimizers in Eq. (C.12) converge to $\int_{[0,\infty)} L/(L+u)\,d\sigma(u)$ for a finite nonnegative measure $\sigma$.
--
--   Let $w$ be a comparison column in the ordered clock form domain whose cutoff forms are eventually bounded by $B$. Then
--   $$
--   (L+\ell)\left(1-\|w-\Omega\|^2-\frac{B}{L}\right)
--   \leq L\,\sigma([0,\infty))+\ell\,\sigma([0,\ell]).
--   $$
--   When $\sigma$ is the exact clock spectral measure of the same seed on the limiting form support, its mass on $[0,\ell]$ gives the admission probability in Eq. (5.2), with the closed endpoint included. A strict margin above $L\,\sigma([0,\infty))$ suffices for positive admission. The estimate allows comparison columns of arbitrary norm. The C.13 recovery and ordered energy bound are hypotheses for a physical application.
-- source:
--   Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, Eqs. (5.2), (C.12) and (C.13). https://arxiv.org/html/2611.34924v1#A3.E13

import Theorems.hex_44.hex_20.Thm_NullConeGravity_finite_cutoff_clock_resolvent
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter MeasureTheory NullConeGravity Set
open scoped NNReal Topology

theorem NullConeGravity.clock_window_mass_of_cutoff_trial
    {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {μ : Measure Y} [IsFiniteMeasure μ]
    {ε : ℝ} (D : FixedAreaClockSector μ ε H) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (Ω : H) (hΩ : ‖Ω‖ = 1) (w : D.formDomain)
    (L : ℝ) (hL : 0 < L) (ℓ : ℝ≥0) (B : ℝ)
    (σ : Measure ℝ≥0) [IsFiniteMeasure σ]
    (budget : ∀ᶠ k : ℕ in atTop, cutoffClockForm D (k : ℝ) w ≤ B)
    (recovery : Tendsto (fun k : ℕ => (inner ℂ Ω
      ((finite_cutoff_clock_resolvent D hε₀ hε₁ (k : ℝ) L
        (Nat.cast_nonneg k) hL Ω hΩ).choose : H)).re)
      atTop (𝓝 (∫ u, L / (L + (u : ℝ)) ∂σ))) :
    (L + (ℓ : ℝ)) * (1 - ‖(w : H) - Ω‖ ^ 2 - B / L)
      ≤ L * σ.real univ + (ℓ : ℝ) * σ.real (Iic ℓ) := by sorry
