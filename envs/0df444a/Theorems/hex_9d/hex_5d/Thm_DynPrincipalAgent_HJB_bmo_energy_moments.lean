-- Prove2me | Theorems.hex_9d.hex_5d.Thm_DynPrincipalAgent_HJB_bmo_energy_moments
-- name    : DynPrincipalAgent.HJB.bmo_energy_moments
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:47:40.51737+00:00
-- url     : https://prove2.me/theorems/9d5dc825-1f13-52e7-92eb-ddde160b6273
-- title:
--   Energy inequality: conditional moments of BMO energy
-- statement:
--   Energy inequality for BMO integrands: all conditional moments of the remaining energy are controlled by the BMO constant.
--
--   Let $(\Omega,\mathcal F,P)$ be a finite measure space with a filtration $\mathbb F=(\mathcal F_s)_{s\ge0}$, and let $\beta$ be an $\mathbb F$-progressive real process. Fix $0\le t\le T$ and suppose $\beta$ is BMO on $[t,T]$ with constant $K$: for every $s\in[t,T]$ and every $A\in\mathcal F_s$,
--   $$\mathbb E\Big[\mathbf 1_A\int_s^T|\beta_r|^2\,dr\Big]\le K\,P(A).$$
--   Then for every $n\in\mathbb N$, every $s\in[t,T]$ and every $A\in\mathcal F_s$,
--   $$\mathbb E\Big[\mathbf 1_A\Big(\int_s^T|\beta_r|^2\,dr\Big)^{n}\Big]\le n!\,K^{n}\,P(A).$$
--   Equivalently, $\mathbb E\big[(\int_s^T|\beta_r|^2dr)^n\,\big|\,\mathcal F_s\big]\le n!\,K^n$ almost surely.
--
--   Summing the series gives the John–Nirenberg (energy) inequality $\mathbb E[\exp(\varepsilon\int_s^T|\beta_r|^2dr)\,|\,\mathcal F_s]\le(1-\varepsilon K)^{-1}$ for $0\le\varepsilon K<1$. These bounds are the basic tool for the BMO processes of Definition 2.1(ii) of the paper (the class $\mathcal A^A$, condition (2.1)). For example, they make $\int_t^T|Z_r|^2dr$ integrable to every power, which the Girsanov arguments (2.2)–(2.4) need.
--
--   **Formalization Note** The energy is a lower Lebesgue integral over real times $r\in[s,T]$, read through `Real.toNNReal`. The BMO bound is stated in set form with `ENNReal.ofReal K`, as in the platform's `IsAA`.
-- source:
--   N. Kazamaki, Continuous Exponential Martingales and BMO, LNM 1579 (Springer 1994), Section 2.1, energy inequalities preceding Theorem 2.2 (John–Nirenberg); applied to the class A^A of Zhang–Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, p. 7, Definition 2.1(ii), condition (2.1).

import Mathlib

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
theorem bmo_energy_moments {Ω : Type} [mΩ : MeasurableSpace Ω] (𝓕 : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) [IsFiniteMeasure P] (β : ℝ≥0 → Ω → ℝ) (hβ : IsStronglyProgressive 𝓕 β)
    (t T : ℝ≥0) (K : ℝ)
    (hK : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[𝓕 s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P
        ≤ ENNReal.ofReal K * P A)
    (n : ℕ) (s : ℝ≥0) (hts : t ≤ s) (hsT : s ≤ T) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) :
    ∫⁻ ω in A, (∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume) ^ n ∂P
      ≤ n.factorial * ENNReal.ofReal K ^ n * P A := by sorry
end DynPrincipalAgent.HJB
