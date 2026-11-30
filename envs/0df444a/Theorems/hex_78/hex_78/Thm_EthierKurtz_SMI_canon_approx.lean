-- Prove2me | Theorems.hex_78.hex_78.Thm_EthierKurtz_SMI_canon_approx
-- name    : EthierKurtz.SMI.canon_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:36:16.239724+00:00
-- url     : https://prove2.me/theorems/78782ebe-0405-4230-9c1a-0404e68908a5
-- title:
--   Martingale approximation of the partial sums of a mixing stationary sequence
-- statement:
--   Let $\mu$ satisfy `CanonHyp μ δ` and let $\sigma^2$ be the long-run variance `canonVar μ`. For every $\varepsilon>0$ there are a filtration $(\mathcal F_k)_{k\ge0}$ on $\mathbb R^{\mathbb Z}$, random variables $(D_k)_{k\ge0}$ and a number $s\ge0$ such that
--
--   1. $(D_k)$ is an identically distributed, square-integrable martingale difference sequence: $D_k$ is $\mathcal F_k$-measurable, $E[D_0]=0$ and $E[D_{k+1}\mid\mathcal F_k]=0$;
--   2. $\frac1n\sum_{k<n}D_k^2\to s$ in probability, and $|s-\sigma^2|\le\varepsilon$;
--   3. for all sufficiently large $N$
--   $$
--   E\Big[\max_{0\le j\le N}\Big(\sum_{k=1}^{j}x_k-\sum_{k<j}D_k\Big)^2\Big]\le\varepsilon N .
--   $$
--
--   Thus the partial sums are, up to a uniformly small error in the maximal $L^2$ sense, the partial sums of a stationary ergodic martingale with variance close to $\sigma^2$; both halves of the invariance principle are deduced from this.
-- source:
--   Ethier & Kurtz, Markov Processes (Wiley 1986), Ch. 7, Sec. 3, proof of Theorem 3.1, pp. 350–351; cf. Merlevède–Peligrad–Utev, Probab. Surveys 3 (2006), coboundary decomposition (14)

import Definitions.hex_8e.hex_92.Def_EthierKurtz_SMI_Canon

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI

theorem canon_approx (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ] (δ : ℝ)
    (h : CanonHyp μ δ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (ℱ : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℤ → ℝ)))
      (D : ℕ → (ℤ → ℝ) → ℝ) (s : ℝ),
      (∀ k, Measurable[ℱ k] (D k)) ∧ (∀ k, MemLp (D k) 2 μ) ∧
      (∀ k, IdentDistrib (D k) (D 0) μ μ) ∧
      (∀ k, μ[D (k + 1) | ℱ k] =ᵐ[μ] 0) ∧ (∫ x, D 0 x ∂μ = 0) ∧ 0 ≤ s ∧
      TendstoInMeasure μ
        (fun (n : ℕ) x => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, D k x ^ 2) atTop (fun _ => s) ∧
      |s - canonVar μ| ≤ ε ∧
      ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
        ∫ x, (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
          (fun j => (∑ k ∈ Finset.range j, (x ((k : ℤ) + 1) - D k x)) ^ 2) ∂μ ≤ ε * N := by
  sorry

end EthierKurtz.SMI
