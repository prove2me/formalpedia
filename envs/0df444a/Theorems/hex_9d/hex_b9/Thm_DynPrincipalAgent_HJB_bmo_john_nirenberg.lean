-- Prove2me | Theorems.hex_9d.hex_b9.Thm_DynPrincipalAgent_HJB_bmo_john_nirenberg
-- name    : DynPrincipalAgent.HJB.bmo_john_nirenberg
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:52:10.771427+00:00
-- url     : https://prove2.me/theorems/9db93013-f2a5-5ae9-b30c-f68ce00029d4
-- title:
--   John–Nirenberg inequality for BMO energy
-- statement:
--   John–Nirenberg (energy) inequality for BMO integrands: the remaining energy of a BMO process has conditional exponential moments of every order below the reciprocal of its BMO constant.
--
--   Let $(\Omega,\mathcal F,P)$ be a finite measure space with a filtration $\mathbb F=(\mathcal F_s)_{s\ge0}$, and let $\beta$ be an $\mathbb F$-progressive real process. Fix $0\le t\le T$ and suppose $\beta$ is BMO on $[t,T]$ with constant $K\ge0$: for every $s\in[t,T]$ and every $A\in\mathcal F_s$,
--   $$\mathbb E\Big[\mathbf 1_A\int_s^T|\beta_r|^2\,dr\Big]\le K\,P(A).$$
--   Then for every $\varepsilon\ge0$ with $\varepsilon K<1$, every $s\in[t,T]$ and every $A\in\mathcal F_s$,
--   $$\mathbb E\Big[\mathbf 1_A\exp\Big(\varepsilon\int_s^T|\beta_r|^2\,dr\Big)\Big]\le\frac{P(A)}{1-\varepsilon K}.$$
--   Equivalently, $\mathbb E[\exp(\varepsilon\int_s^T|\beta_r|^2dr)\,|\,\mathcal F_s]\le(1-\varepsilon K)^{-1}$ almost surely.
--
--   This is the exponential integrability enjoyed by the processes of the class $\mathcal A^A$ of the paper (Definition 2.1(ii), condition (2.1)). It is a standard ingredient in Girsanov arguments with BMO drifts, such as those behind the weak formulation (2.2)–(2.4).
--
--   **Formalization Note** The exponent uses the Bochner integral of $\beta^2$ over real times $r\in[s,T]$, read through `Real.toNNReal`. The BMO hypothesis is in set form with lower integrals, as in the platform's `IsAA`.
-- source:
--   N. Kazamaki, Continuous Exponential Martingales and BMO, LNM 1579 (Springer 1994), Theorem 2.2 (John–Nirenberg inequality) and the energy inequalities before it; applied to the class A^A of Zhang–Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, p. 7, Definition 2.1(ii), condition (2.1).

import Mathlib

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
theorem bmo_john_nirenberg {Ω : Type} [mΩ : MeasurableSpace Ω] (𝓕 : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) [IsFiniteMeasure P] (β : ℝ≥0 → Ω → ℝ) (hβ : IsStronglyProgressive 𝓕 β)
    (t T : ℝ≥0) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[𝓕 s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P
        ≤ ENNReal.ofReal K * P A)
    (ε : ℝ) (hε : 0 ≤ ε) (hεK : ε * K < 1)
    (s : ℝ≥0) (hts : t ≤ s) (hsT : s ≤ T) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp (ε * ∫ r in Icc (s : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂P
      ≤ ENNReal.ofReal (1 - ε * K)⁻¹ * P A := by sorry
end DynPrincipalAgent.HJB
