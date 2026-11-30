-- Prove2me | Theorems.hex_5b.hex_b7.Thm_EthierKurtz_SMI_canonical_invariance
-- name    : EthierKurtz.SMI.canonical_invariance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:25:32.483599+00:00
-- url     : https://prove2.me/theorems/5bb73640-d5a4-4714-8845-3246b894f6fd
-- title:
--   Theorem 3.1 in canonical coordinates — stationary-sequence invariance principle
-- statement:
--   This is Theorem 3.1 of Ethier–Kurtz, Chapter 7, stated for the canonical realization of the sequence.
--
--   Let $\mu$ be a probability measure on the path space $\mathbb R^{\mathbb Z}$ with coordinates $x_k$, invariant under the left shift $(x_k)_k\mapsto(x_{k+1})_k$. Assume $E_\mu[x_k]=0$ for every $k$, and that for some $\delta>0$ every coordinate lies in $L^{2+\delta}(\mu)$. Put $p=\frac{2+\delta}{1+\delta}$ and let $\varphi_p(m)$ be the $L^p$ mixing coefficient between $\sigma(x_k:k\le 0)$ and $\sigma(x_k:k\ge m)$. If
--
--   $$
--   \sum_{m=0}^\infty \varphi_p(m)^{\delta/(1+\delta)}<\infty ,
--   $$
--
--   then the ordered series $c=\sum_{k\ge 0}E_\mu[x_1x_{k+2}]$ converges, $\sigma^2=E_\mu[x_1^2]+2c\ge 0$, and the scaled partial-sum processes
--
--   $$
--   X_n(t)=\frac{1}{\sqrt{n+1}}\sum_{k=1}^{\lfloor (n+1)t\rfloor}x_k
--   $$
--
--   converge to a centered Brownian motion with variance parameter $\sigma^2$, in the full functional sense of `ConvergesToContinuousGaussian` (a joint realization with the correct prelimit path laws, Gaussian finite-dimensional limit laws with covariance $\sigma^2\min(s,t)$, and almost-sure uniform convergence on compacts).
--
--   The general statement for an arbitrary probability space reduces to this one by passing to the law of the whole sequence, since all hypotheses and conclusions depend only on that law.
-- source:
--   Ethier & Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), Ch. 7, Sec. 3, Theorem 3.1, pp. 350–351; mixing coefficient (2.3)/(3.1), pp. 345–346

import Definitions.hex_78.hex_30.Def_EthierKurtz_ConvergesToContinuousGaussian
import Definitions.hex_03.hex_f0.Def_EthierKurtz_stationaryLpMixing
import Definitions.hex_02.hex_67.Def_EthierKurtz_stationaryPartialSums

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI

theorem canonical_invariance (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ]
    (hshift : Measure.map (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ = μ)
    (hcentered : ∀ k, ∫ x, x k ∂μ = 0) (δ : ℝ) (hδ : 0 < δ)
    (hmoment : ∀ k, MemLp (fun x : ℤ → ℝ => x k) (ENNReal.ofReal (2 + δ)) μ)
    (hmixing : (∑' m : ℕ, (stationaryLpMixing μ (fun k (x : ℤ → ℝ) => x k)
      ((2 + δ) / (1 + δ)) m) ^ (δ / (1 + δ))) < ∞) :
    ∃ c : ℝ,
      Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
        ∫ x, x 1 * x ((k : ℤ) + 2) ∂μ) atTop (𝓝 c) ∧
      0 ≤ (∫ x, (x 1) ^ 2 ∂μ) + 2 * c ∧
      ConvergesToContinuousGaussian (fun _ : ℕ => μ)
        (stationaryPartialSums (fun k (x : ℤ → ℝ) => x k))
        (fun t _ _ => (t : ℝ) * ((∫ x, (x 1) ^ 2 ∂μ) + 2 * c)) := by sorry

end EthierKurtz.SMI
