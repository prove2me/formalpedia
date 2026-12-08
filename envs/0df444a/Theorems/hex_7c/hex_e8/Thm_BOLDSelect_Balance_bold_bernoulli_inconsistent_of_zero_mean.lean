-- Prove2me | Theorems.hex_7c.hex_e8.Thm_BOLDSelect_Balance_bold_bernoulli_inconsistent_of_zero_mean
-- name    : BOLDSelect.Balance.bold_bernoulli_inconsistent_of_zero_mean
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:17:09.700107+00:00
-- url     : https://prove2.me/theorems/7ce8b765-ff9a-5da5-8722-6f27b933f4e4
-- title:
--   Bernoulli BOLD is not consistent once a sample mean hits $0$
-- statement:
--   A run of BOLD with Bernoulli outputs in which some alternative has sample mean $0$ is not consistent, as long as the current best sample mean stays in the interior.
--
--   Let $x^0,x^1,\dots$ be a run of BOLD (Figure 1) with Bernoulli outputs, along an arbitrary observation path $W$ and from an arbitrary initial vector $\theta^0$. Write $N^n$ for the sample sizes and $\theta^n$ for the sample means. Suppose that at some stage $n_0$ an alternative $z$ has been sampled, $N^{n_0}_z>0$, with sample mean $\theta^{n_0}_z=0$. Suppose further that at every stage $n\ge n_0$:
--
--   1. $\arg\max_x\theta^n_x=\{b_n\}$ is a singleton with $0<\theta^n_{b_n}<1$;
--   2. some $y\neq b_n$ has $\Gamma^n_{b_n,y}<\infty$.
--
--   Then $z$ is never sampled after $n_0$, that is, $N^n_z=N^{n_0}_z$ for all $n\ge n_0$. In particular, $N^n_z\not\to\infty$, so the consistency of Theorem 1 fails along this run.
--
--   For independent Bernoulli observations, the first observation of a suboptimal $z$ is $0$ with probability $1-\mu_z$$\,>0$. The conclusion therefore describes how Theorem 1 can fail for this family with positive probability, whenever the other alternatives keep sample means in the interior. This contrasts with the paper's remark (p. 3372) that Step 1 accommodates discrete sampling distributions.
--
--   **Formalization Note** The run is `IsBOLD Fam θ0 w xs`, with `sampleCount` and `sampleMean` as in the platform definitions. The family is $\theta\mapsto(1-p)\delta_0+p\,\delta_1$ with $p=\max(0,\min(1,\theta))$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Figure 1 (BOLD algorithm, eqs. (10)-(13)), p. 3372; remark on Step 1 and discrete distributions, p. 3372; Theorem 1 (consistency), p. 3374; Bernoulli family

import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_bernoulli_inconsistent_of_zero_mean {M : ℕ}
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M) (hxs : IsBOLD Fam θ0 w xs)
    (z : Fin M) (n0 : ℕ) (hNz : 0 < sampleCount xs n0 z) (hθz : sampleMean θ0 w xs n0 z = 0)
    (hrest : ∀ n, n0 ≤ n → ∃ b : Fin M, argmaxSet (sampleMean θ0 w xs n) = {b} ∧
      (0 < sampleMean θ0 w xs n b ∧ sampleMean θ0 w xs n b < 1) ∧ ∃ y : Fin M, y ≠ b ∧
        gammaRate Fam (sampleCount xs n) (sampleMean θ0 w xs n) b y ≠ ⊤) :
    (∀ n, n0 ≤ n → sampleCount xs n z = sampleCount xs n0 z) ∧
      ¬ Tendsto (fun n => sampleCount xs n z) atTop atTop := by sorry

end BOLDSelect.Balance
