-- Prove2me | Theorems.hex_59.hex_f5.Thm_IdentityTesting39_ExactRadius_head_laws
-- name    : IdentityTesting39.ExactRadius.head_laws
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:42:00.639949+00:00
-- url     : https://prove2.me/theorems/59f5d758-1630-4b87-8978-84eec82da38c
-- title:
--   Prepared tail laws for the large-atom lower bound (§§6.1–6.3)
-- statement:
--   There are absolute constants $K,j_1>0$ with the following property. Let $q$ be a probability vector on a finite label set $\iota$, let $i_0$ be a largest label with $h=q_{i_0}\in[1/8,1)$, put $\alpha=1-h$ and $T=\iota\setminus\{i_0\}$, let $\varepsilon$ be a nonempty strict radius and let $n>0$ with $n\alpha\ge1$. Suppose a feasible excess witness of $J_n^+(q,\varepsilon)$ (scalar moment tuples on $T$ with $\sum_{i\in T}e_i\ge\varepsilon$, means summing to one with the head) has objective
--
--   $$\max\Bigl\{n\sum_{i}T_{q_i}(r_i),\ n^2\sum_{i\in T}\Phi_{q_i}(w_i)\Bigr\}\le j,\qquad 0<j\le j_1 .$$
--
--   Then there are independent nonnegative tail laws $\mu_i$ ($i\in T$) with finite second moments, means $r_i$, total mean $\beta=\sum_T r_i$ and total variance $V$, such that, with $r_{i_0}=1-\beta$:
--
--   1. $\beta\le 15/16$ and $nV\le K\sqrt j$;
--   2. $\Pr\bigl(\sum_{i\in T}(U_i-q_i)_+\le\varepsilon\bigr)\le 1/100$ (strict excess margin);
--   3. the product of the Poisson mixtures $\mathbb E\,\mathrm{Poi}(nU_i)$ (with $\mathrm{Poi}(n(1-\beta))$ at the head) is within total variation $Kj^{1/4}$ of $\mathrm{Poi}(nr)$;
--   4. $n\sum_{i\in\iota}(\sqrt{r_i}-\sqrt{q_i})^2\le K\sqrt j$.
--
--   These laws are obtained in §§6.1–6.2 from minimum-variance scalar laws by projecting tail means up to the reference, then raising the expected tail excess by a fixed multiple $L$ of its standard deviation; the estimates are those of §6.3.
--
--   **Formalization Note** The head law is $\delta_0$; the witness is an element of `feasibleMoments q ε (.excess i₀)`.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §6.1 (printed pp.7–8: projections, Δ± bounds, variance bound (12)), §6.2 (printed p.8: strict excess margin, failure probability ≤ 2/L²), §6.3 (printed p.9: χ²/TV mixture bounds via (9),(10), mean law via (11)); Appendix C.3, C.5

import Definitions.hex_49.hex_d0.Def_IdentityTesting39_ExactRadius_PoissonExperiments

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace IdentityTesting39.ExactRadius

/-- §§6.1–6.3, printed pp.7–9: the prepared and augmented tail laws and their estimates. -/
theorem head_laws :
    ∃ K j₁ : ℝ, 0 < K ∧ 0 < j₁ ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n j : ℝ) (i₀ : ι)
      (x : MomentFamily ι),
      ProbabilityVector q → StrictRadius q ε → Largest q i₀ →
      1/8 ≤ q i₀ → q i₀ < 1 → 0 < n → 1 ≤ n*(1-q i₀) →
      x ∈ feasibleMoments q ε (.excess i₀) → objective q (.excess i₀) n x ≤ j →
      0 < j → j ≤ j₁ →
      ∃ μ : ι → Measure ℝ, μ i₀ = Measure.dirac 0 ∧
        (∀ i, i ≠ i₀ → NonnegativeSecondMomentLaw (μ i)) ∧
        let β := ∑ i ∈ Finset.univ.erase i₀, scalarMean (μ i)
        let V := ∑ i ∈ Finset.univ.erase i₀, scalarVariance (μ i)
        let r : ι → ℝ := fun i => if i = i₀ then 1 - β else scalarMean (μ i)
        β ≤ 15/16 ∧ n*V ≤ K*Real.sqrt j ∧
        (Measure.pi μ {U | ∑ i ∈ Finset.univ.erase i₀, max (U i - q i) 0 ≤ ε}).toReal ≤ 1/100 ∧
        MarkovChainCLT.tvDist
          (Measure.pi (fun i => if i = i₀ then poissonMeasure (Real.toNNReal (n*(1-β)))
            else scalarPoissonMixture n (μ i))) (poissonExperiment n r) ≤
          K*Real.sqrt (Real.sqrt j) ∧
        n * ∑ i, (Real.sqrt (r i) - Real.sqrt (q i))^2 ≤ K*Real.sqrt j := by sorry

end IdentityTesting39.ExactRadius
