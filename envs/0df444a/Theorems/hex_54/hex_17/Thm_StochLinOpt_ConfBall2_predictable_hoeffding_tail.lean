-- Prove2me | Theorems.hex_54.hex_17.Thm_StochLinOpt_ConfBall2_predictable_hoeffding_tail
-- name    : StochLinOpt.ConfBall2.predictable_hoeffding_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:12.700464+00:00
-- url     : https://prove2.me/theorems/541784c3-9b44-405a-8042-a75dc61737b0
-- title:
--   Azuma–Hoeffding tail with predictable coefficients for $[-1,1]$-valued observations
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal F_i)_{i\ge0}$ and fix $N\in\mathbb N$. For rounds $1\le i<N$ let
--
--   1. $\ell_i$ be an $\mathcal F_{i+1}$-measurable observation with $\ell_i\in[-1,1]$;
--   2. $c_i$ be an $\mathcal F_i$-measurable version of its conditional mean, $c_i\in[-1,1]$ and $\mathbb E[\ell_i\mid\mathcal F_i]=c_i$ almost surely;
--   3. $s_i$ be an $\mathcal F_i$-measurable (predictable) coefficient with $|s_i|\le K$.
--
--   Then for all $a,v>0$,
--
--   $$P\Big(\sum_{i=1}^{N-1}s_i(\ell_i-c_i)\ge a\ \text{ and }\ \sum_{i=1}^{N-1}s_i^2\le v\Big)\le\exp\Big(-\frac{a^2}{2v}\Big).$$
--
--   The noise $\eta_i=\ell_i-c_i$ has conditional mean zero and lies in an interval of length $2$, so by Hoeffding's lemma it is conditionally $1$-sub-Gaussian; the statement is the resulting Azuma–Hoeffding bound in which the deterministic step sizes are replaced by random predictable coefficients and their (random) quadratic variation is controlled on the event $\{\sum s_i^2\le v\}$. It plays the role of Freedman's inequality (Theorem 4) in the confidence argument for ConfidenceBall$_2$ (proof of Lemma 14), where the coefficients are $s_i=2E_i\,x_i^\top(\hat\mu_i-\mu)/(1+w_i^2)$; unlike Freedman's bound it does not need a step bound $b$, which makes it valid for the full noise range $|\eta_i|\le2$ of the model.
--
--   **Formalization Note** Rounds are indexed by `Finset.Ico 1 N`; the filtration is a Mathlib `Filtration ℕ m`, and the bound $K$ on the coefficients only serves integrability.
-- source:
--   Dani, Hayes, Kakade, Stochastic Linear Optimization under Bandit Feedback, COLT 2008, http://colt2008.cs.helsinki.fi/papers/80-Dani.pdf, §5.2.1 (proof of Lemma 14, p. 9), used here in place of Theorem 4 (Freedman); Hoeffding's lemma: W. Hoeffding, JASA 58 (1963), Lemma 1.

import Mathlib
open MeasureTheory

namespace StochLinOpt.ConfBall2

theorem predictable_hoeffding_tail {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℕ m) (ℓ c s : ℕ → Ω → ℝ) (N : ℕ) {K a v : ℝ}
    (ha : 0 < a) (hv : 0 < v)
    (hℓm : ∀ i ∈ Finset.Ico 1 N, Measurable[F (i + 1)] (ℓ i))
    (hℓb : ∀ i ∈ Finset.Ico 1 N, ∀ ω, ℓ i ω ∈ Set.Icc (-1 : ℝ) 1)
    (hcm : ∀ i ∈ Finset.Ico 1 N, Measurable[F i] (c i))
    (hcb : ∀ i ∈ Finset.Ico 1 N, ∀ ω, c i ω ∈ Set.Icc (-1 : ℝ) 1)
    (hcond : ∀ i ∈ Finset.Ico 1 N, P[ℓ i | F i] =ᵐ[P] c i)
    (hsm : ∀ i ∈ Finset.Ico 1 N, Measurable[F i] (s i))
    (hsb : ∀ i ∈ Finset.Ico 1 N, ∀ ω, |s i ω| ≤ K) :
    P {ω | a ≤ ∑ i ∈ Finset.Ico 1 N, s i ω * (ℓ i ω - c i ω) ∧
        ∑ i ∈ Finset.Ico 1 N, s i ω ^ 2 ≤ v} ≤
      ENNReal.ofReal (Real.exp (-a ^ 2 / (2 * v))) := by sorry

end StochLinOpt.ConfBall2
