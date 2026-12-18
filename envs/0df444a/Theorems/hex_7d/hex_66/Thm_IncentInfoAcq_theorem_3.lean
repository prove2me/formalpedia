-- Prove2me | Theorems.hex_7d.hex_66.Thm_IncentInfoAcq_theorem_3
-- name    : IncentInfoAcq.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:41.851621+00:00
-- url     : https://prove2.me/theorems/7d662a55-74ee-5c91-a306-bb656cfe3b41
-- title:
--   Theorem 3 — when the principal values savings, cutoffs are optimal for every $c\in\mathcal C$ iff for every linear cost iff increasing elasticity below 1
-- statement:
--   When the principal values savings (risk-neutral agent, implementation problem (5)), the following are equivalent.
--   1. For every cost function $c \in \mathcal C$ and every implementable target $\bar\lambda$, there exists an optimal transfer that is a cutoff transfer.
--   2. For every increasing linear cost function $c(\lambda) = k\lambda$ with $k > 0$ and every implementable target $\bar\lambda$, there exists an optimal transfer that is a cutoff transfer.
--   3. $\varphi$ satisfies increasing elasticity below 1: $x \mapsto \min\{\eta(x), 1\}$ is weakly increasing.
--
--   Differences from the source:
--   - encoding: C = {c ∈ C¹([0, ∞)) : c(0) = 0, c nondecreasing and convex} (Assumption 1) → CostClassC c: ContDiffOn ℝ 1 c [0, ∞), c 0 = 0, MonotoneOn and ConvexOn on [0, ∞); reason: c : ℝ → ℝ used on [0, ∞) only; C¹ on the closed half-line is one-sided at 0
--   - encoding: optimal for a target λ̄: solves the relaxed problem (5) and induces truthful reporting (p. 26) → IsOptimalForTarget: feasible for (5) (admissible, λ̄ ∈ argmax_{µ ≥ 0} E(µ; t) − c(µ), IR), least E(λ̄; ·) among feasible transfers, zero report displacement optimal at λ̄; reason: IC in (5) is membership in the argmax (footnote 24); 'optimal' requires attaining the infimum C(λ̄)
--   - encoding: transfer t : ℝ → [0, 1] of θ − a with lim_{x→±∞} t(x) = 0 (p. 9) → IsAdmissible t: measurable, [0, 1]-valued, Tendsto t (cocompact ℝ) (𝓝 0); reason: measurability makes expected transfers integrals; the cocompact limit is the limit at ±∞
--   - encoding: E(λ; t) = max_a ∫ t(θ′ − a) φ(θ′; s, λ) dθ′, E(0; t) = 0 (p. 10, footnote 12) → E ϕ λ t: supremum over report displacements b = a − s of ∫ t(x − b) φ(x; 0, λ) dx (a set in [0, 1]), 0 for λ ≤ 0; reason: the value does not depend on s (footnote 14) and the maximum is attained (Lemma 5), so it is the supremum
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, Theorem 3, §6, pp. 26–27; proof pp. 58–65

import Mathlib
import Definitions.hex_97.hex_66.Def_IncentInfoAcq_Implementation
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity

namespace IncentInfoAcq

/-- **Theorem 3** (arXiv:2410.13978v5, §6, pp. 26–27; proof pp. 58–65). When the principal values
savings (risk-neutral agent, problem (5)), the following are equivalent.
1. For every cost function `c ∈ C` and every implementable target `λ̄`, there exists an optimal
   transfer that is a cutoff transfer.
2. For every increasing linear cost function `c(λ) = kλ` with `k > 0` and every implementable target
   `λ̄`, there exists an optimal transfer that is a cutoff transfer.
3. The signal density `ϕ` satisfies increasing elasticity below 1.

**Formalization Note** "Optimal for `λ̄`" (`IsOptimalForTarget`) is: feasible for (5) (IC as
membership of `λ̄` in the argmax, footnote 24), least expected transfer `E(λ̄; ·)` among feasible
transfers, and truthful reporting at `λ̄`. An implementable target is nonnegative. -/
theorem theorem_3 (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) :
    List.TFAE
      [∀ c : ℝ → ℝ, CostClassC c → ∀ lbar : ℝ, Implementable ϕ c lbar →
          ∃ d, 0 ≤ d ∧ IsOptimalForTarget ϕ c lbar (cutoff d),
        ∀ k : ℝ, 0 < k → ∀ lbar : ℝ, Implementable ϕ (fun μ => k * μ) lbar →
          ∃ d, 0 ≤ d ∧ IsOptimalForTarget ϕ (fun μ => k * μ) lbar (cutoff d),
        IncreasingElasticityBelow ϕ] := by sorry

end IncentInfoAcq
