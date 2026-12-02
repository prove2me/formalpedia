-- Prove2me | Theorems.hex_bc.hex_fd.Thm_BOLDSelect_Balance_bold_sampleMean_lil_rate_gaussian
-- name    : BOLDSelect.Balance.bold_sampleMean_lil_rate_gaussian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:46:20.384914+00:00
-- url     : https://prove2.me/theorems/bcfd053e-69b0-5aa4-9015-4ec9bcab5d4a
-- title:
--   Normal case: BOLD sample means converge at LIL rate $O(\sqrt{\log\log n/n})$
-- statement:
--   For normal sampling distributions, the sample means produced by BOLD converge to the true means at the rate $O(\sqrt{\log\log n/n})$ of the law of the iterated logarithm, almost surely.
--
--   Let $M>2$ alternatives have normal sampling distributions $F_x=\mathcal N(\mu_x,\lambda_x^2)$, $\lambda_x^2>0$, with distinct means. Run BOLD (Figure 1) on independent samples, with arbitrary initial estimates $\theta^0$, and let $\theta^n_x$ be the sample mean of alternative $x$ after $n$ steps. Then, almost surely, there is a constant $C$ (depending on the sample path) such that for all sufficiently large $n$ and every $x$,
--
--   $$
--   |\theta^n_x-\mu_x|\le C\sqrt{\frac{\log\log n}{n}} .
--   $$
--
--   The proof outlines of Theorems 3 and 4 in the source (pp. 3374–3375) rely on bounds of order $O(\sqrt{n\log\log n})$ and $O(\sqrt{\log\log n/n})$, which come from this rate. It combines the law of the iterated logarithm for each alternative's observations with Theorem 2 (all sample sizes are of the same order, hence linear in $n$).
--
--   **Formalization Note** The normal family is $\mathrm{Fam}_x(\theta)=\mathcal N(\theta,s_x)$ with `s x ≠ 0`. Sample means are `sampleMean`. For $\log\log n<0$ the square root is $0$ in Lean, but only large $n$ matter.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, proof outlines of Theorems 3 and 4, pp. 3374-3375 (O(sqrt(loglog n / n)) bounds); Theorem 2, p. 3374; normal case, p. 3371 and p. 3375

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_sampleMean_lil_rate_gaussian
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x,
      |sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n x - μ x|
        ≤ C * Real.sqrt (Real.log (Real.log n) / n) := by sorry

end BOLDSelect.Balance
