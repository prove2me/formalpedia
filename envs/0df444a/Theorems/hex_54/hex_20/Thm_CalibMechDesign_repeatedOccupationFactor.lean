-- Prove2me | Theorems.hex_54.hex_20.Thm_CalibMechDesign_repeatedOccupationFactor
-- name    : CalibMechDesign.repeatedOccupationFactor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:26:22.7173+00:00
-- url     : https://prove2.me/theorems/542058b0-fb1e-5d63-ae3e-843ba83c07a9
-- title:
--   Finite-horizon occupation factors through the observed allocation menu
-- statement:
--   Fix a finite repeated mechanism, a prior $\rho$ on its state-device pairs, an independent type distribution $f$, and a behavioral strategy that always participates. At each positive horizon $T$ there are reporting lotteries $b_s(\cdot\mid\theta)$, equal for states with identical allocation menus, such that
--   $$\nu^T(a,\theta,m,s)=\rho(s)f(\theta)b_s(m\mid\theta)\varphi(a\mid m,s).$$
--
--   If the strategy assigns a message a constant probability at all histories and dates for a given type, its averaged probability is that same constant.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.1: finite-horizon play law (C.2), occupation measure (14), and the partition defined before (C.21). Finite-horizon conditional factorization.

import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic
open CalibMechDesign MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

theorem CalibMechDesign.repeatedOccupationFactor {Ω E Θ M A : Type*} [Fintype Ω] [Fintype E] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace M] [DiscreteMeasurableSpace M]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure (Ω × E)) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : M → Ω × E → A → ℝ) (hφ : ∀ m s, φ m s ∈ stdSimplex ℝ A)
    (st : AgentStrategy Θ M A) (hs : IsRepStrategy st) (T : ℕ) (hT : 0 < T) :
    ∃ b : (Ω × E) → Θ → M → ℝ, (∀ s θ, b s θ ∈ stdSimplex ℝ M) ∧
      (∀ s s', (∀ m, φ m s = φ m s') → b s = b s') ∧
      (∀ s θ m (c : ℝ), (∀ t (h : Fin t → Rec Θ M A), ((st.σ t (h,θ)) {m}).toReal = c) → b s θ m = c) ∧
      ∀ a θ m s, occupationMsg ρ f a0 (repeatedAsDyn φ) st T a θ m s =
        (ρ {s}).toReal * f θ * b s θ m * φ m s a := by sorry
