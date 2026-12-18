-- Prove2me | Theorems.hex_66.hex_7d.Thm_StratMisrep_proposition_1
-- name    : StratMisrep.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:26.133817+00:00
-- url     : https://prove2.me/theorems/667d17d8-e1e2-5a79-96c5-ade0a7462895
-- title:
--   Proposition 1 — with convex $Q_E$ the optimal contest is no-tension, then no-effort, then efficient
-- statement:
--   Suppose $Q_E$ is convex on $\Theta$. For every $\alpha \in (0,1)$ and every optimal contest $(Q_\alpha, U_\alpha)$ there are cutoff types $\underline\theta \le \theta^{(1)} \le \theta^{(2)} \le \bar\theta$ such that $(\underline\theta, \theta^{(1)})$ is the no-tension region, $(\theta^{(1)}, \theta^{(2)})$ the no-effort region and $(\theta^{(2)}, \bar\theta)$ the efficient region.
--
--   Differences from the source:
--   - reading: the optimal contest / (Q, U) is optimal → every optimal solution (Q, U) of (P̂_α) for the stated (n, k) (IsOptimal: admissible and objective ≥ that of every admissible pair); reason: Lemma 3 reduces the design problem to (P̂_α) (p. 10); the proofs treat an arbitrary optimum
--   - reading: (P̂_α): Q is monotone and feasible → Q : Θ → [0,1] monotone satisfying the cumulative constraint (ĉIF) for the Q_E of (n, k); reason: the paper uses (ĉIF) in every proof and states (p. 12, Lemma 5 quoted from Che et al. 2013) that for monotone symmetric allocations interim feasibility is equivalent to (ĉIF)
--   - reading: U′(θ) with footnote 7's convention (any subgradient, or the left and right derivative) → U′ ∈ [0, η] as U nondecreasing and η-Lipschitz on Θ; every pointwise statement about U′(θ) as one about the right derivative (HasDerivWithinAt U c (Ici θ) θ); reason: footnote 7 allows the one-sided derivatives; the right derivative is what the proofs use (p. 23, types θ′ ∈ (θ, s))
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Proposition 1, p. 14

import Mathlib
import Definitions.hex_a8.hex_04.Def_StratMisrep_Program
import Definitions.hex_7d.hex_48.Def_StratMisrep_Regions

namespace StratMisrep

/-- **Proposition 1** (arXiv:2603.04173v1, Proposition 1, p. 14). Suppose `Q_E` is convex on `Θ`.
For every `α ∈ (0, 1)` and every optimal contest `(Q_α, U_α)` there are cutoffs
`θ̲ ≤ θ⁽¹⁾ ≤ θ⁽²⁾ ≤ θ̄` such that `(θ̲, θ⁽¹⁾)` is the no-tension region, `(θ⁽¹⁾, θ⁽²⁾)` the no-effort
region and `(θ⁽²⁾, θ̄)` the efficient region.

**Formalization Note** "The optimal contest" is every optimal solution of `(P̂_α)` for the given
`n > k ≥ 1`. -/
theorem proposition_1 (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (η α : ℝ) (hk : 1 ≤ k) (hkn : k < n)
    (hη : 0 < η) (hconv : ConvexOn ℝ (Set.Icc D.lo D.hi) (QE D n k))
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (Q U : ℝ → ℝ) (hopt : IsOptimal D η α n k Q U) :
    ∃ θ1 θ2 : ℝ, PropOneForm D η n k Q U θ1 θ2 := by sorry

end StratMisrep
