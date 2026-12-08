-- Prove2me | Theorems.hex_5f.hex_43.Thm_QDriftConc_corollary_3_4
-- name    : QDriftConc.corollary_3_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:06.762632+00:00
-- url     : https://prove2.me/theorems/5f43f1c5-4a02-5302-a50f-d1341dc610fe
-- title:
--   Corollary 3.4 (corrected: both conditional variances are bounded) — matrix Freedman inequality
-- statement:
--   Let $(\Omega,\mu)$ be a probability space with a filtration $(\mathcal F_k)_{k\ge0}$, and let $B_0,\dots,B_N$ be random $d\times d$ complex matrices forming a martingale: $B_k$ is $\mathcal F_k$-measurable and integrable, and $\mathbb E[B_k\mid\mathcal F_{k-1}]=B_{k-1}$ ($1\le k\le N$). Let $C_k=B_k-B_{k-1}$ and $R,v\ge0$ with, almost surely,
--   $$\|C_k\|\le R,\qquad \Big\|\sum_{k=1}^N\mathbb E_{k-1}C_kC_k^\dagger\Big\|\le v,\qquad \Big\|\sum_{k=1}^N\mathbb E_{k-1}C_k^\dagger C_k\Big\|\le v .$$
--   Then for every $\tau>0$
--   $$\Pr\big[\|B_N-B_0\|\ge\tau\big]\le2d\exp\Big(\frac{-\tau^2/2}{v+R\tau/3}\Big).$$
--
--   Differences from the source:
--   - correction: only ‖Σ_k E_{k−1} C_kC_k†‖ ≤ v is assumed → both ‖Σ E_{k−1} C_kC_k†‖ ≤ v and ‖Σ E_{k−1} C_k†C_k‖ ≤ v; reason: Fact 3.2 (Tropp [47, Cor. 1.3], p. 14), from which the corollary is derived, bounds the maximum of the two; counterexample to the printed form: d = N = 100, C_k = ε_k e_k e_1† with independent signs, R = v = 1, gives ‖B_N − B_0‖ = 10 surely while 2d·exp(−50/(1 + 10/3)) ≈ 0.002
--   - generalization: conditioning on B_{k−1}, …, B_0 (Eq. (B3)) → any filtration to which B is adapted; reason: the natural filtration of B is a special case
--   - encoding: matrix-valued (conditional) expectation → entrywise conditional expectation (condExpMat); reason: the same matrix
--   - encoding: the bound at v + Rτ/3 = 0 (R = v = 0) → Lean's x/0 = 0 makes the right side 2d; reason: the printed expression is undefined there; in that case B_N = B_0 a.s., so nothing is lost
-- source:
--   Chen, Huang, Kueng, Tropp, Concentration for random product formulas, arXiv:2008.11751v4, Corollary 3.4 (p. 14)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels
import Definitions.hex_6e.hex_12.Def_QDriftConc_Basic

open scoped Matrix ComplexOrder ENNReal
open MeasureTheory QDriftCompiler

namespace QDriftConc

/-- **Corollary 3.4** (p. 14; corrected: both conditional variances are bounded, as in
Fact 3.2). Let `B_0, …, B_N` be a `d × d` complex matrix martingale for a filtration `(ℱ_k)` on
a probability space (adapted, integrable, `E[B_k | ℱ_{k−1}] = B_{k−1}`), with differences
`C_k = B_k − B_{k−1}` obeying `‖C_k‖ ≤ R`, `‖Σ_{k=1}^N E_{k−1} C_k C_k†‖ ≤ v` and
`‖Σ_{k=1}^N E_{k−1} C_k† C_k‖ ≤ v` almost surely. Then for every `τ > 0`
`Pr[‖B_N − B_0‖ ≥ τ] ≤ 2d exp(−(τ²/2)/(v + Rτ/3))`. -/
theorem corollary_3_4 {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (N : ℕ) (B : ℕ → Ω → Op d)
    (hadapt : ∀ k ≤ N, ∀ i j, StronglyMeasurable[ℱ k] fun ω => B k ω i j)
    (hint : ∀ k ≤ N, ∀ i j, Integrable (fun ω => B k ω i j) μ)
    (hmart : ∀ k, 1 ≤ k → k ≤ N → ∀ i j,
      μ[fun ω => B k ω i j | ℱ (k - 1)] =ᵐ[μ] fun ω => B (k - 1) ω i j)
    (R v : ℝ) (hR0 : 0 ≤ R) (hv0 : 0 ≤ v)
    (hR : ∀ k, 1 ≤ k → k ≤ N → ∀ᵐ ω ∂μ, opNorm (B k ω - B (k - 1) ω) ≤ R)
    (hv1 : ∀ᵐ ω ∂μ, opNorm (∑ k ∈ Finset.Icc 1 N, condExpMat (ℱ (k - 1)) μ
      (fun ω' => (B k ω' - B (k - 1) ω') * (B k ω' - B (k - 1) ω')ᴴ) ω) ≤ v)
    (hv2 : ∀ᵐ ω ∂μ, opNorm (∑ k ∈ Finset.Icc 1 N, condExpMat (ℱ (k - 1)) μ
      (fun ω' => (B k ω' - B (k - 1) ω')ᴴ * (B k ω' - B (k - 1) ω')) ω) ≤ v) :
    ∀ τ : ℝ, 0 < τ →
      (μ {ω | τ ≤ opNorm (B N ω - B 0 ω)}).toReal ≤
        2 * d * Real.exp (-(τ ^ 2 / 2) / (v + R * τ / 3)) := by sorry

end QDriftConc
