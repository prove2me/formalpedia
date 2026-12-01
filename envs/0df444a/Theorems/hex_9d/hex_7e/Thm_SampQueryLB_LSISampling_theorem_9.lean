-- Prove2me | Theorems.hex_9d.hex_7e.Thm_SampQueryLB_LSISampling_theorem_9
-- name    : SampQueryLB.LSISampling.theorem_9
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:00:50.401374+00:00
-- url     : https://prove2.me/theorems/9d7e4e23-2fe1-504c-ad48-703f30b434a8
-- title:
--   Theorem 9 — sampling $L$-smooth targets satisfying $\mathrm{LSI}(\alpha)$ needs $\Omega(\kappa)$ queries, $\kappa=L/\alpha$, for $d\ge C\log^2(2\kappa)$, even from a common Gaussian $4$-warm start
-- statement:
--   A potential $V$ on $\mathbb R^d$ has the target $\pi_V(dx)\propto e^{-V(x)}dx$. It is **$L$-smooth** if $\|\nabla V(x)-\nabla V(y)\|\le L\|x-y\|$ for all $x,y$ (Definition 2.1), and a probability measure $\mu$ on $\mathbb R^d$ satisfies **$\mathrm{LSI}(\alpha)$** if $\mathrm{Ent}_\mu(f^2)\le\frac2\alpha\int\|\nabla f\|^2d\mu$ for every $f\in C_c^\infty(\mathbb R^d)$, where $\mathrm{Ent}_\mu(g)=\int g\log g\,d\mu-(\int g\,d\mu)\log(\int g\,d\mu)$ (Definition 2.3). A sampling algorithm (§2.2) draws a seed $\omega\sim\mathrm{Unif}[0,1]$, makes adaptive exact first-order queries $y\mapsto(V(y),\nabla V(y))$, stops by a Borel rule after $N$ queries and outputs a point $X$; in the warm-start model it also receives one sample $X_{\mathrm{init}}\sim\nu$, independent of the seed. $S^{d-1}$ is the unit sphere of $\mathbb R^d$ and $\log$ is the natural logarithm.
--
--   **Theorem 9 (Lower bound for smooth LSI sampling).** There are universal constants $c,C,\kappa_0>0$ such that the following holds. Let $L\ge\alpha>0$, $\kappa:=L/\alpha\ge\kappa_0$, $d\ge C\log^2(2\kappa)$, and $\varepsilon\in(0,\frac1{10}]$. There exist even potentials $W_u\in C^\infty(\mathbb R^d)$, $u\in S^{d-1}$, with targets $\mu_u$, such that for every $u$:
--
--   1. $W_u$ is $L$-smooth, $W_u(0)=0$, and $0$ is its unique minimizer.
--   2. $\mu_u$ satisfies $\mathrm{LSI}(\alpha)$.
--   3. $\dfrac{d\nu}{d\mu_u}\le4$ for a fixed centered Gaussian $\nu$ depending only on $(d,L,\alpha)$.
--   4. Sampling from the class $\{\mu_u:u\in S^{d-1}\}$ with accuracy $\varepsilon$ in total variation requires
--   $$\sup_{u\in S^{d-1}}\mathbb E[N_u]\ \ge\ c\,\kappa$$
--   exact value-and-gradient queries, where $N_u$ is the number of queries of the algorithm on $W_u$.
--
--   The bound holds even when the minimizer is known and the common warm start $\nu$ is available to the algorithm. It shows that, in the condition number, sampling under a log-Sobolev inequality is harder than strongly log-concave sampling, for which $\tilde O(\sqrt\kappa)$ queries suffice from a warm start in this range of dimensions, and it matches the $\tilde O(\kappa)$ upper bounds for log-Sobolev sampling at constant accuracy up to logarithmic factors.
--
--   **Formalization Note.** Item 4 is stated in the warm-start model of §2.2: it quantifies over every algorithm that receives one initial sample $X_{\mathrm{init}}\sim\nu$ and an independent seed, has $N<\infty$ almost surely on every $W_u$, and has output law within total variation $\varepsilon$ of $\mu_u$ for every $u$; the conclusion is $c\kappa\le\sup_u\mathbb E_{W_u,\nu}[N]$ with the supremum taken in $[0,\infty]$. An algorithm without initial sample is the special case whose maps ignore $X_{\mathrm{init}}$, so the statement contains the seed-only reading of item 4. The source's proof (§8.4, via Corollary 8.11) is written for seed-only algorithms; since $\nu$ is one fixed law, the same for all $u$, an initial sample from $\nu$ is extra randomness independent of the hidden direction and the argument is unchanged. The Gaussian $\nu$ is chosen after $(L,\alpha,d)$ and before $\varepsilon$ and the family, which encodes "depending only on $(d,L,\alpha)$"; "centered Gaussian" is Mathlib's `IsGaussian` (every continuous linear functional has a Gaussian law) with mean zero. Item 3 is $\nu\ll\mu_u$ with $d\nu/d\mu_u\le4$ $\mu_u$-almost everywhere, the source's definition of a $4$-warm start. "Potential" includes $\int e^{-W_u}<\infty$, stated explicitly. "Unique minimizer $0$" is $W_u(0)<W_u(x)$ for $x\ne0$. "The minimizer is known" needs no encoding: it is $0$ for every member, and a fixed algorithm may use this.
--
--   Differences from the source:
--   - encoding: the §2.2 algorithm, given one sample $X_{\mathrm{init}}\sim\nu$ ("a common warm start is available") → `WarmAlgorithm d` (published model of this mission): Borel query maps, stopping sets and output maps of $((x_{\mathrm{init}},\omega),h_t)$, $\omega\sim\mathrm{Unif}[0,1]$ independent of $x_{\mathrm{init}}$; reason: the paper's warm-start model; seed-only algorithms are the maps that ignore $x_{\mathrm{init}}$
--   - encoding: "with accuracy $\varepsilon$ in total variation" → `TVAtMost (outputLaw A (W u) ν) (gibbs (W u)) ε` for every $u$, together with $N<\infty$ a.s. (`FiniteQueriesAS`); reason: TV $\le\varepsilon$ iff every measurable set is within $\varepsilon$; §2.2 requires $N<\infty$ a.s. on every potential considered
--   - encoding: $\sup_u\mathbb E[N_u]\ge c\kappa$ → `ENNReal.ofReal (c * (L / α)) ≤ ⨆ u, expectedQueries A (W u) ν` in $[0,\infty]$; reason: the expected number of queries may be infinite
--   - encoding: $d\ge C\log^2(2\kappa)$ → `C * Real.log (2 * (L / α)) ^ 2 ≤ d` with $d$ a natural number; reason: $\log^2 x=(\log x)^2$, natural logarithm (§2)
-- source:
--   Zhou, Suzuki, Towards the Query Complexity of Sampling under Strong Log-Concavity and Log-Sobolev Inequalities, arXiv:2611.05813 (held version dated November 3, 2026, sha256 966f8fc0…184c), p. 66–67, Theorem 9 (PDF p. 69–70); proof §8.4, p. 82–83 (PDF p. 85–86)

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities

open MeasureTheory ProbabilityTheory OAI.LogConcaveSampling SampQueryLB.WarmSLC
open scoped ENNReal ContDiff

namespace SampQueryLB.LSISampling

theorem theorem_9 :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ κ0 : ℝ, 0 < κ0 ∧
      ∀ L α : ℝ, 0 < α → α ≤ L → κ0 ≤ L / α →
      ∀ d : ℕ, C * Real.log (2 * (L / α)) ^ 2 ≤ (d : ℝ) →
      ∃ ν : Measure (Point d), IsGaussian ν ∧ MeanZero ν ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 10 →
      ∃ W : Metric.sphere (0 : Point d) 1 → Point d → ℝ,
        (∀ u, ContDiff ℝ ∞ (W u) ∧ IntegrableGibbs (W u) ∧ ∀ x, W u (-x) = W u x) ∧
        (∀ u, LSmooth (W u) L ∧ W u 0 = 0 ∧ ∀ x, x ≠ 0 → W u 0 < W u x) ∧
        (∀ u, SatisfiesLSI (gibbs (W u)) α) ∧
        (∀ u, IsWarm ν (gibbs (W u)) 4) ∧
        ∀ A : WarmAlgorithm d,
          (∀ u, FiniteQueriesAS A (W u) ν ∧ TVAtMost (outputLaw A (W u) ν) (gibbs (W u)) ε) →
          ENNReal.ofReal (c * (L / α)) ≤ ⨆ u, expectedQueries A (W u) ν := by sorry

end SampQueryLB.LSISampling
