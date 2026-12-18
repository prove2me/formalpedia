-- Prove2me | Theorems.hex_71.hex_f8.Thm_StratMisrep_lemma_7
-- name    : StratMisrep.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:09.4956+00:00
-- url     : https://prove2.me/theorems/71f82fe0-9b1e-5304-b4c8-d22dee8f240d
-- title:
--   Lemma 7 — Case 1b ($Q=U$, $U'=0$ on an interval) does not occur in an optimal contest
-- statement:
--   Let $\alpha \in (0,1)$ and let $(Q, U)$ be optimal for $(\hat P_\alpha)$. There is no non-empty open interval $(a, b) \subseteq \Theta$ on which $Q(\theta) = U(\theta)$ and $U'(\theta) = 0$ (right derivative) for every type $\theta$.
--
--   Differences from the source:
--   - reading: Case 1b does not occur in the optimal solution → no non-empty open interval (a, b) ⊆ Θ with Q = U and U′ = 0 at every point; reason: Case 1b (p. 28) is an interval of the partition with Q = U and U′ = 0; the lemma excludes such an interval
--   - reading: the optimal contest / (Q, U) is optimal → every optimal solution (Q, U) of (P̂_α) for the stated (n, k) (IsOptimal: admissible and objective ≥ that of every admissible pair); reason: Lemma 3 reduces the design problem to (P̂_α) (p. 10); the proofs treat an arbitrary optimum
--   - reading: (P̂_α): Q is monotone and feasible → Q : Θ → [0,1] monotone satisfying the cumulative constraint (ĉIF) for the Q_E of (n, k); reason: the paper uses (ĉIF) in every proof and states (p. 12, Lemma 5 quoted from Che et al. 2013) that for monotone symmetric allocations interim feasibility is equivalent to (ĉIF)
--   - reading: U′(θ) with footnote 7's convention (any subgradient, or the left and right derivative) → U′ ∈ [0, η] as U nondecreasing and η-Lipschitz on Θ; every pointwise statement about U′(θ) as one about the right derivative (HasDerivWithinAt U c (Ici θ) θ); reason: footnote 7 allows the one-sided derivatives; the right derivative is what the proofs use (p. 23, types θ′ ∈ (θ, s))
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Lemma 7, p. 28

import Mathlib
import Definitions.hex_a8.hex_04.Def_StratMisrep_Program

namespace StratMisrep

/-- **Lemma 7** (arXiv:2603.04173v1, Lemma 7, p. 28). Case 1b does not occur in an optimal
solution: if `(Q, U)` is optimal for `(P̂_α)`, `α ∈ (0, 1)`, there is no non-empty open interval
`(a, b) ⊆ Θ` on which `Q(θ) = U(θ)` and `U′(θ) = 0` for every type `θ`.

**Formalization Note** Case 1b (p. 28) is `Q = U` and `U′ = 0` on an interval of the partition;
`U′` is the right derivative. -/
theorem lemma_7 (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (η α : ℝ) (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (Q U : ℝ → ℝ) (hopt : IsOptimal D η α n k Q U) :
    ¬ ∃ a b : ℝ, D.lo ≤ a ∧ a < b ∧ b ≤ D.hi ∧
      ∀ θ ∈ Set.Ioo a b, Q θ = U θ ∧ HasDerivWithinAt U 0 (Set.Ici θ) θ := by sorry

end StratMisrep
