-- Prove2me | Theorems.hex_d5.hex_3e.Thm_BOLDSelect_Balance_gammaRate_bounded_of_frozen_bernoulli
-- name    : BOLDSelect.Balance.gammaRate_bounded_of_frozen_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:11:50.321729+00:00
-- url     : https://prove2.me/theorems/d53efd60-a0a1-5963-b653-4566f04166c2
-- title:
--   Bernoulli: the BOLD rate (11) stays bounded for a frozen alternative
-- statement:
--   For Bernoulli outputs, the BOLD rate $\Gamma^n_{s,z}$ stays bounded when the alternative $z$ is eventually no longer sampled, whatever happens to the counts of $s$.
--
--   Let every alternative have Bernoulli outputs. Consider two alternatives $s,z$ along a sequence of times $n$, with sample counts $N^n_s,N^n_z$ and sample means $\theta^n_s,\theta^n_z$. Suppose that:
--
--   1. $z$ is frozen: for all large $n$, $N^n_z=K$ and $\theta^n_z=p$, for a fixed count $K\in\mathbb N$ and a fixed mean $p\in(0,1)$;
--   2. $\theta^n_s\to\mu_s\in(0,1)$.
--
--   Then there is a finite constant $C$ such that, for all large $n$,
--   $$\Gamma^n_{s,z}=N^n_sI_s(u^n_{s,z};\theta^n_s)+N^n_zI_z(u^n_{s,z};\theta^n_z)\le C .$$
--   No assumption is made on $N^n_s$, which may tend to infinity.
--
--   This is the Bernoulli case of the boundedness step in the outline of Theorem 1 (p. 3374): "$\Gamma^n_{x^*,n,z}$ is bounded from above" for an alternative $z$ that is sampled only finitely often. Since $\Gamma^n_{x^*,n,x}$ grows for alternatives sampled infinitely often, BOLD must eventually choose $z$ in (13). The platform's general version `gammaRate_bounded_of_frozen` needs a parameter-space hypothesis that Bernoulli outputs do not satisfy.
--
--   **Formalization Note** $\Gamma^n_{s,z}$ is `gammaRate Fam (N n) (θ n) s z` in $[0,\infty]$, and $C$ is an element of $[0,\infty)$. The family is $\theta\mapsto(1-\bar\theta)\delta_0+\bar\theta\delta_1$ with $\bar\theta$ the clamp of $\theta$ to $[0,1]$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 4, pp. 3373-3374, discussion of the proof of Theorem 1: Gamma^n_(x*,n,z) is bounded from above when z is sampled finitely often; (11) on p. 3372; Bernoulli family

import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem gammaRate_bounded_of_frozen_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (s z : Fin M) (μs : ℝ) (hμs : 0 < μs ∧ μs < 1)
    (p : ℝ) (hp : 0 < p ∧ p < 1) (K : ℕ)
    (hNz : ∀ᶠ n in atTop, N n z = K) (hθz : ∀ᶠ n in atTop, θ n z = p)
    (hθsl : Tendsto (fun n => θ n s) atTop (𝓝 μs)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ n in atTop, gammaRate Fam (N n) (θ n) s z ≤ C := by sorry

end BOLDSelect.Balance
