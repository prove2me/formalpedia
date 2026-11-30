-- Prove2me | Theorems.hex_a2.hex_bf.Thm_WangRenyiEntropy_Noninteger_two_prior_lower_bound
-- name    : WangRenyiEntropy.Noninteger.two_prior_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:09:17.094061+00:00
-- url     : https://prove2.me/theorems/a2bfb91c-96f3-50c6-bdd7-720af59bae3b
-- title:
--   Two-prior (Le Cam) lower bound for Poissonized Rényi entropy estimation
-- statement:
--   The two-prior argument at the end of the proof of Theorem 3.2, for an arbitrary family of laws.
--
--   Let $\Theta$ be a measurable space, $\pi_0,\pi_1$ probability measures on $\Theta$, and $\theta\mapsto p_\theta$ a family of laws on $d$ symbols with measurable coordinates. Let $M\ge0$, $\varepsilon\in\mathbb R$ and levels $h_0,h_1$ with $|h_0-h_1|>4\varepsilon$. Suppose that for $b\in\{0,1\}$
--   $$\pi_b\{\theta:\ |H_\alpha(p_\theta)-h_b|>\varepsilon\}\le\frac1{100},$$
--   and that the Poissonized count mixtures $Q_b(c)=\int\prod_i\mathrm{Poi}(Mp_{\theta,i})(c_i)\,d\pi_b(\theta)$ satisfy
--   $$\sum_{c\in\mathbb N^d}|Q_0(c)-Q_1(c)|\le\frac1{10}.$$
--   Then for every randomized estimator $A$ that observes a word of length $\mathrm{Poi}(M)$ with iid letters, some $\theta$ has
--   $$\Pr_{p_\theta}\big[|A-H_\alpha(p_\theta)|\le\varepsilon\big]<\frac35 .$$
--
--   The counts are sufficient for the Poissonized word, so the $\ell_1$ distance between the two word mixtures equals that of the count mixtures; an estimator succeeding with probability $3/5$ everywhere would distinguish the two mixtures with total success $2(3/5-1/100)>1+1/10$, which is impossible. This is the deduction from Conditions (1) and (2) on printed p.10.
-- source:
--   Qisheng Wang, Settling the Sample Complexity of Rényi Entropy Estimation, STOC 2027 submission #447, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/447.pdf, printed pp. 9-10 (proof of Theorem 3.2, deduction from Conditions (1)-(2))

import Mathlib
import Definitions.hex_53.hex_56.Def_WangRenyiEntropy_Noninteger_Estimator
import Definitions.hex_35.hex_97.Def_WangRenyiEntropy_Noninteger_HardInstance

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace WangRenyiEntropy.Noninteger

theorem two_prior_lower_bound {Θ : Type} [MeasurableSpace Θ] (α : ℝ) (d : ℕ)
    (M ε h₀ h₁ : ℝ) (hM : 0 ≤ M)
    (π₀ π₁ : Measure Θ) [IsProbabilityMeasure π₀] [IsProbabilityMeasure π₁]
    (P : Θ → Law d) (hP : ∀ i, Measurable fun θ => (P θ).val i)
    (hsep : 4 * ε < |h₀ - h₁|)
    (hconc₀ : π₀ {θ | ε < |entropy α (P θ) - h₀|} ≤ 1 / 100)
    (hconc₁ : π₁ {θ | ε < |entropy α (P θ) - h₁|} ≤ 1 / 100)
    (htv : ∑' c : Fin d → ℕ, ENNReal.ofReal |(∫⁻ θ, countLaw M (P θ) {c} ∂π₀).toReal -
        (∫⁻ θ, countLaw M (P θ) {c} ∂π₁).toReal| ≤ 1 / 10) :
    ∀ A : Estimator (PoissonWord d), ∃ θ : Θ,
      successProbability (poissonWordLaw M (P θ)) A (entropy α (P θ)) ε < (3 / 5 : ℝ≥0∞) := by sorry

end WangRenyiEntropy.Noninteger
