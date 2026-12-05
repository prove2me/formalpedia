-- Prove2me | Theorems.hex_4a.hex_4a.Thm_StochKolmogorov_Extinct_excessive_grid_maximal
-- name    : StochKolmogorov.Extinct.excessive_grid_maximal
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T06:54:28.308483+00:00
-- url     : https://prove2.me/theorems/4a4abbef-6093-5931-b393-2dfbbb9e2342
-- title:
--   Grid maximal inequality for an excessive function of a Kolmogorov SDE
-- statement:
--   Let $X$ be the solution family of the stochastic Kolmogorov system under Assumption 1.1, and let $h$ be a measurable function, nonnegative on the open orthant $\mathbb{R}^{n,\circ}_+$, such that for some $T>0$ and every interior starting point $x$,
--   $$\mathbb{E}_x\, h(X(T)) \le h(x).$$
--   Then for every interior $x$ and every $\lambda>0$,
--   $$\mathbb{P}_x\{\exists k\in\mathbb{N}:\ h(X(kT))\ge\lambda\} \le \frac{h(x)}{\lambda}.$$
--   By the Markov property, $k\mapsto h(X(kT))$ is a nonnegative supermartingale, and the bound is Ville's maximal inequality. This is the step (5.13)-(5.14) of the source, stated for a general excessive function.
-- source:
--   Hening and Nguyen, Coexistence and extinction for stochastic Kolmogorov systems, Ann. Appl. Probab. 28 (2018); arXiv:1704.06984v1, Section 5, proof of Theorem 5.1, p. 24, (5.13)-(5.14)

import Mathlib
import Definitions.hex_45.hex_22.Def_StochKolmogorov_Extinct_Extinction

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace StochKolmogorov.Extinct

open EthierKurtz

theorem excessive_grid_maximal {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (C : Coeffs n) (B : ℝ≥0 → Ω → SDEState n)
    (X : SDEState n → ℝ≥0 → Ω → SDEState n) (hX : IsSolutionFamily P C B X)
    (c : SDEState n) (γb : ℝ) (hA : Assumption11 C c γb)
    (h : SDEState n → ℝ) (hmeas : Measurable h) (hnn : ∀ x ∈ openOrthant n, 0 ≤ h x)
    (T : ℝ≥0) (hT : 0 < T)
    (hexc : ∀ x ∈ openOrthant n,
      Integrable (fun ω => h (X x T ω)) P ∧ ∫ ω, h (X x T ω) ∂P ≤ h x) :
    ∀ x ∈ openOrthant n, ∀ lam : ℝ, 0 < lam →
      P {ω | ∃ k : ℕ, lam ≤ h (X x ((k : ℝ≥0) * T) ω)} ≤ ENNReal.ofReal (h x / lam) := by sorry

end StochKolmogorov.Extinct
