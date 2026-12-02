-- Prove2me | Theorems.hex_75.hex_8c.Thm_BOLDSelect_Balance_root_increment_lil_gaussian
-- name    : BOLDSelect.Balance.root_increment_lil_gaussian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:26:19.324535+00:00
-- url     : https://prove2.me/theorems/758cb350-2acf-5d41-bacb-f332c47315dd
-- title:
--   Normal case: $|u^{n+m}_{x,y}-u^n_{x,y}|=O(\sqrt{\log\log n/n})$ for $m=O(\sqrt{n\log\log n})$
-- statement:
--   For normal sampling distributions, adding $m=O(\sqrt{n\log\log n})$ samples changes the solution of equation (10) by only $O(\sqrt{\log\log n/n})$, almost surely. This holds along any allocation sequence in which both alternatives have been sampled a linear number of times.
--
--   Let every alternative $x$ have the normal family $F_x(\theta)=\mathcal N(\theta,\lambda_x^2)$ with $\lambda_x^2>0$, and true means $\mu_x$. Let the observations $W_{x,k}$ be mutually independent, with $W_{x,k}\sim F_x(\mu_x)$. For an allocation sequence $x^0,x^1,\dots$, let $N^n_x$ be the number of samples of $x$ among the first $n$, and let $\theta^n_x$ be the corresponding sample mean (with an arbitrary initial value $\theta^0_x$ while $N^n_x=0$). Write $u^n_{x,y}$ for the solution of (10) between $\theta^n_x$ and $\theta^n_y$, with counts $N^n$ and means $\theta^n$.
--
--   Fix alternatives $x,y$ and constants $c>0$, $K\ge0$. Then there is a constant $C$ such that, almost surely, for every allocation sequence and all sufficiently large $n$ the following holds. Whenever $N^n_x\ge cn$, $N^n_y\ge cn$, and $m\le K\sqrt{n\log\log n}$,
--
--   $$
--   \big|u^{n+m}_{x,y}-u^n_{x,y}\big|\le C\sqrt{\frac{\log\log n}{n}} .
--   $$
--
--   This is the second step of the source's proof outline of Theorem 3 (p. 3375): "For any $m\sim O(\sqrt{n\log\log n})$, it follows that $|u^n_{x^*,x}-u^{n+m}_{x^*,x}|=O\big(\sqrt{\log\log n/n}\big)$". It is stated here for normal sampling distributions (the case of Chen and Ryzhov 2019b, cited on p. 3375) and for any pair $x,y$. The linear lower bound on the sample sizes is supplied in the source by Theorem 2.
--
--   **Formalization Note** The almost-sure event does not depend on the allocation sequence, which is quantified inside it; the BOLD sequence is one instance. Variances are nonnegative reals `s x` with `s x ≠ 0`. The solution of (10) is `root`, counts are `sampleCount`, and sample means are `sampleMean`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, proof outline of Theorem 3, p. 3375 (second bullet: for any m ~ O(sqrt(n loglog n)), |u^n_{x*,x} - u^{n+m}_{x*,x}| = O(sqrt(loglog n / n))); equation (10), p. 3371; normal rate function, p. 3371; normal case of Chen and Ryzhov (2019b), cited p. 3375

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem root_increment_lil_gaussian {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Fin M → ℝ) (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (x y : Fin M) (c K : ℝ) (hc : 0 < c) (hK : 0 ≤ K) :
    ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ xs : ℕ → Fin M, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (m : ℝ) ≤ K * Real.sqrt (n * Real.log (Real.log n)) →
      c * n ≤ sampleCount xs n x → c * n ≤ sampleCount xs n y →
      |root Fam (sampleCount xs (n + m)) (sampleMean θ0 (fun z k => W z k ω) xs (n + m)) x y -
        root Fam (sampleCount xs n) (sampleMean θ0 (fun z k => W z k ω) xs n) x y|
        ≤ C * Real.sqrt (Real.log (Real.log n) / n) := by sorry

end BOLDSelect.Balance
