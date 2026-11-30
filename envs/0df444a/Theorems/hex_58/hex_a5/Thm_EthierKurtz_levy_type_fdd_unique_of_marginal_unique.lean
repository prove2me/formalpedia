-- Prove2me | Theorems.hex_58.hex_a5.Thm_EthierKurtz_levy_type_fdd_unique_of_marginal_unique
-- name    : EthierKurtz.levy_type_fdd_unique_of_marginal_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T12:06:52.262335+00:00
-- url     : https://prove2.me/theorems/58a5e840-ebcc-4d91-a29b-0f36daf822f2
-- title:
--   One-dimensional uniqueness for all time-shifted problems implies uniqueness of finite-dimensional distributions
-- statement:
--   Let $d\in\mathbb N$, and let $a,b,\nu$ be arbitrary coefficient fields on $[0,\infty)\times\mathbb R^d$ (covariance, drift, jump measure), with $L_t$ the associated compensated Lévy-type operator and the martingale-problem solution notion `SolvesLevyTypeMartingaleProblem` (jointly measurable process, prescribed initial law, and
--   $$E\Big[\Big(f(X_t)-f(X_s)-\int_s^t L_uf(X_u)\,du\Big)\prod_{i} h_i(X_{r_i})\Big]=0$$
--   for $f\in C_c^\infty$, $r_i\le s\le t$, $h_i$ bounded continuous). For $s\ge0$ write $a^{(s)}(t,x)=a(t+s,x)$, and similarly $b^{(s)},\nu^{(s)}$, for the time-shifted coefficients.
--
--   **Statement.** Suppose that for every $s\ge0$ and every initial probability law $\mu'$, any two solutions of the martingale problem for the shifted coefficients $(a^{(s)},b^{(s)},\nu^{(s)})$ with initial law $\mu'$ (on possibly different probability spaces) have the same one-dimensional distributions at every time. Then for every probability law $\mu$, any two solutions $X^{(1)},X^{(2)}$ of the martingale problem for $(a,b,\nu)$ with initial law $\mu$ have the same finite-dimensional distributions: for every $n$ and times $t_1,\dots,t_n\ge0$,
--   $$\operatorname{Law}_{P_1}\big(X^{(1)}_{t_1},\dots,X^{(1)}_{t_n}\big)=\operatorname{Law}_{P_2}\big(X^{(2)}_{t_1},\dots,X^{(2)}_{t_n}\big).$$
--
--   This is the time-inhomogeneous (space–time) form of Ethier–Kurtz, Chapter 4, Theorem 4.2: uniqueness of one-dimensional distributions for all initial laws determines all finite-dimensional distributions. No regularity of the coefficients is needed.
--
--   **Formalization Note.** The times $t_i$ are arbitrary (unordered, possibly repeated); both sample spaces are `Type`s.
-- source:
--   Stewart N. Ethier and Thomas G. Kurtz, Markov Processes: Characterization and Convergence, Wiley, 1986, Chapter 4, Section 4, Theorem 4.2, printed p. 184, applied to the space–time form of the nonautonomous operator of Chapter 8, Section 3, equation (3.21).

import Definitions.hex_ad.hex_e6.Def_EthierKurtz_levyTypeOperator
import Definitions.hex_e9.hex_94.Def_EthierKurtz_SolvesLevyTypeMartingaleProblem

open MeasureTheory Filter
open scoped NNReal Topology ContDiff

theorem EthierKurtz.levy_type_fdd_unique_of_marginal_unique (d : ℕ)
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (hmarg : ∀ (s : ℝ≥0) (μ' : Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure μ' →
      ∀ (Ω₁ : Type) (m₁ : MeasurableSpace Ω₁),
        letI : MeasurableSpace Ω₁ := m₁
        ∀ P₁ : Measure Ω₁, IsProbabilityMeasure P₁ →
          ∀ X₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin d),
            SolvesLevyTypeMartingaleProblem (fun z => a (z.1 + s, z.2))
              (fun z => b (z.1 + s, z.2)) (fun z => ν (z.1 + s, z.2)) μ' P₁ X₁ →
            ∀ (Ω₂ : Type) (m₂ : MeasurableSpace Ω₂),
              letI : MeasurableSpace Ω₂ := m₂
              ∀ P₂ : Measure Ω₂, IsProbabilityMeasure P₂ →
                ∀ X₂ : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin d),
                  SolvesLevyTypeMartingaleProblem (fun z => a (z.1 + s, z.2))
                    (fun z => b (z.1 + s, z.2)) (fun z => ν (z.1 + s, z.2)) μ' P₂ X₂ →
                  ∀ t : ℝ≥0, Measure.map (X₁ t) P₁ = Measure.map (X₂ t) P₂)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
    (X₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin d))
    (hX₁ : SolvesLevyTypeMartingaleProblem a b ν μ P₁ X₁)
    (Ω₂ : Type) [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (X₂ : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin d))
    (hX₂ : SolvesLevyTypeMartingaleProblem a b ν μ P₂ X₂)
    (n : ℕ) (t : Fin n → ℝ≥0) :
    Measure.map (fun w i => X₁ (t i) w) P₁ = Measure.map (fun w i => X₂ (t i) w) P₂ := by sorry
