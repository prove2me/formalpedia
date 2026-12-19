-- Prove2me | Theorems.hex_79.hex_98.Thm_IncentInfoAcq_theorem_1_v2
-- name    : IncentInfoAcq.theorem_1_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:03:16.073777+00:00
-- url     : https://prove2.me/theorems/79981000-108b-5968-8143-c0937734f130
-- title:
--   Theorem 1 — cutoff transfers are optimal for every cost iff for every increasing convex $C^1$ cost iff increasing elasticity above 1 (corrected: $\liminf_{\lambda\to\infty}c(\lambda)>1$)
-- statement:
--   **Main result.** For a signal density $\varphi$ the following are equivalent.
--   1. For every cost function, there exists an optimal transfer that is a cutoff transfer.
--   2. For every increasing, convex, and continuously differentiable cost function, there exists an optimal transfer that is a cutoff transfer.
--   3. $\varphi$ satisfies increasing elasticity above 1: $x \mapsto \max\{\eta(x), 1\}$ is weakly increasing.
--
--   Cost functions are lower semicontinuous on $[0,\infty)$ and such that the agent's choice of precision $\lambda(t) = \max[\arg\max_\lambda E(\lambda;t) - c(\lambda)]$ is defined for every admissible transfer, and satisfy $\liminf_{\lambda\to\infty}c(\lambda)>1$ (correction).
--
--   Differences from the source:
--   - reading: 'every cost function', with λ(t) = max[argmax E(·; t) − c(·)] presupposed to exist (footnote 18, p. 12; p. 15) → costs with WellPosed ϕ c: for every admissible t, argmax_{λ ≥ 0} E(λ; t) − c(λ) has a largest element; reason: the paper's presupposition; read literally the result fails for c ≡ 0 and Gaussian ϕ (E(·; d) = 2Φ(λd) − 1 increases strictly to 1, so no transfer has an optimal precision and no transfer is optimal); it covers footnote 18's sufficient conditions and every test cost of the necessity proof (increasing, convex, C¹, tending to +∞)
--   - encoding: lower semicontinuous cost c(λ) of the precision λ ∈ [0, ∞) (p. 8) → c : ℝ → ℝ with LowerSemicontinuousOn c [0, ∞); reason: precisions are nonnegative; the values of c at negative arguments are never used
--   - reading: increasing, convex, and continuously differentiable cost function → MonotoneOn, ConvexOn and ContDiffOn ℝ 1 on [0, ∞) (one-sided derivative at 0); reason: the paper uses 'increasing' for weakly increasing (footnote 7, Appendix A) and costs are defined on [0, ∞)
--   - encoding: transfers valued through a utility u, strictly increasing with u(0) = 0, u(1) = 1 (p. 9) → transfers paid in utils (u = id); reason: p. 10: equivalent and without loss of generality; the statement for a general u is this one after t ↦ u ∘ t
--   - encoding: transfer t : ℝ → [0, 1] of θ − a with lim_{x→±∞} t(x) = 0 (p. 9) → IsAdmissible t: measurable, [0, 1]-valued, Tendsto t (cocompact ℝ) (𝓝 0); reason: measurability makes expected transfers integrals; the cocompact limit is the limit at ±∞
--   - encoding: E(λ; t) = max_a ∫ t(θ′ − a) φ(θ′; s, λ) dθ′, E(0; t) = 0 (p. 10, footnote 12) → E ϕ λ t: supremum over report displacements b = a − s of ∫ t(x − b) φ(x; 0, λ) dx (a set in [0, 1]), 0 for λ ≤ 0; reason: the value does not depend on s (footnote 14) and the maximum is attained (Lemma 5), so it is the supremum
--   - encoding: optimal transfer: solves problem (1) and induces truthful reporting (p. 12) → IsOptimal: admissible, λ(t′) ≤ λ(t) for every admissible t′, and the zero report displacement is optimal at λ(t); reason: problem (1) maximizes λ under IC and IR, with the principal's tie-break λ(t) = max argmax (p. 15); when no transfer induces positive precision every transfer is optimal (footnote 26, p. 45)
--   - correction: 'every cost function' → costs with $\liminf_{\lambda\to\infty}c(\lambda)>1$ (in addition to well-posedness); reason: for Gaussian $\varphi$ and the continuous cost $c(\lambda)=\max\{0,\,2\Phi(\sqrt\lambda)-1-(1+\lambda^{1/4})^{-1}\}$, which increases to $1=\sup E$, the agent's problem is well posed for every admissible transfer but the precisions induced by cutoffs $d\to0$ are unbounded, so no optimal transfer exists. The source mentions $\lim_{\lambda\to+\infty}c(\lambda)>1$ only as a sufficient condition for the argmax to exist (footnote 18, p. 12); it is needed for an optimal transfer to exist. Since rewards lie in $[0,1]$, the condition bounds the precisions the agent can be induced to choose
--
--   **Formalization Note.** This statement supersedes `IncentInfoAcq.theorem_1`, which did not bound the cost from below at infinity and was disproved. It has not been proved.
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, Theorem 1, p. 14; proof pp. 45–55

import Mathlib
import Definitions.hex_9f.hex_b1.Def_IncentInfoAcq_AgentProblem
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity

namespace IncentInfoAcq

/-- **Theorem 1** (Wu, *Incentivizing Information Acquisition*, arXiv:2410.13978v5, p. 14). The
following are equivalent.
1. For every cost function, there exists an optimal transfer that is a cutoff transfer.
2. For every increasing, convex and continuously differentiable cost function, there exists an
   optimal transfer that is a cutoff transfer.
3. The signal density `ϕ` satisfies increasing elasticity above 1.

**Formalization Note** Cost functions are lower semicontinuous on `[0, ∞)` (the model's standing
assumption, p. 8) and range over those for which the agent's problem is well posed (`WellPosed`:
for every admissible transfer the agent's argmax has a largest element, the presupposition of
`λ(t)`, p. 15, and footnote 18). "Increasing" is weakly increasing; convexity and `C¹` are on
`[0, ∞)`.

Corrected version: costs are in addition bounded away from `1` from above at infinity,
`liminf_{λ→∞} c(λ) > 1` (footnote 18's sufficient condition). Without it the induced precisions of
cutoff transfers can be unbounded and no optimal transfer exists (Gaussian `ϕ`, a continuous cost
increasing to `1` slowly). -/
theorem theorem_1_v2 (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) :
    List.TFAE
      [∀ c : ℝ → ℝ, LowerSemicontinuousOn c (Set.Ici 0) → WellPosed ϕ c →
          (∃ L : ℝ, 1 < L ∧ ∀ᶠ lam in Filter.atTop, L ≤ c lam) →
          ∃ d, 0 ≤ d ∧ IsOptimal ϕ c (cutoff d),
        ∀ c : ℝ → ℝ, MonotoneOn c (Set.Ici 0) → ConvexOn ℝ (Set.Ici 0) c →
          ContDiffOn ℝ 1 c (Set.Ici 0) → WellPosed ϕ c →
          (∃ L : ℝ, 1 < L ∧ ∀ᶠ lam in Filter.atTop, L ≤ c lam) → ∃ d, 0 ≤ d ∧ IsOptimal ϕ c (cutoff d),
        IncreasingElasticityAbove ϕ 1] := by sorry

end IncentInfoAcq
