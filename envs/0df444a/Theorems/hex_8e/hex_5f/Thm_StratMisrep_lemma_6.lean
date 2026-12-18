-- Prove2me | Theorems.hex_8e.hex_5f.Thm_StratMisrep_lemma_6
-- name    : StratMisrep.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:10.513521+00:00
-- url     : https://prove2.me/theorems/8e5f9116-352b-52b8-91c7-0f0d8667ed2c
-- title:
--   Lemma 6 — where (ĉIF) is slack in an optimal contest, $U=Q$ and $U'\in\{0,\eta\}$
-- statement:
--   Let $\alpha \in (0,1)$ and let $(Q, U)$ be optimal for $(\hat P_\alpha)$. If $\mathcal Q(\theta) - \int_\theta^{\bar\theta} Q_E(t)\, dF(t) < 0$ at a type $\theta$, then (A) $U(\theta) = Q(\theta)$, and (B) either $U'(\theta) = \eta$ or $U'(\theta) = 0$, where $U'$ is the right derivative.
--
--   Differences from the source:
--   - reading: the optimal contest / (Q, U) is optimal → every optimal solution (Q, U) of (P̂_α) for the stated (n, k) (IsOptimal: admissible and objective ≥ that of every admissible pair); reason: Lemma 3 reduces the design problem to (P̂_α) (p. 10); the proofs treat an arbitrary optimum
--   - reading: (P̂_α): Q is monotone and feasible → Q : Θ → [0,1] monotone satisfying the cumulative constraint (ĉIF) for the Q_E of (n, k); reason: the paper uses (ĉIF) in every proof and states (p. 12, Lemma 5 quoted from Che et al. 2013) that for monotone symmetric allocations interim feasibility is equivalent to (ĉIF)
--   - reading: U′(θ) with footnote 7's convention (any subgradient, or the left and right derivative) → U′ ∈ [0, η] as U nondecreasing and η-Lipschitz on Θ; every pointwise statement about U′(θ) as one about the right derivative (HasDerivWithinAt U c (Ici θ) θ); reason: footnote 7 allows the one-sided derivatives; the right derivative is what the proofs use (p. 23, types θ′ ∈ (θ, s))
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Lemma 6, p. 27

import Mathlib
import Definitions.hex_a8.hex_04.Def_StratMisrep_Program

namespace StratMisrep

/-- **Lemma 6** (arXiv:2603.04173v1, Lemma 6, p. 27). If `(Q, U)` is optimal for `(P̂_α)`,
`α ∈ (0, 1)`, then at every type `θ` with `𝒬(θ) − ∫_θ^θ̄ Q_E(t) dF(t) < 0`:
(A) `U(θ) = Q(θ)`, and (B) either `U′(θ) = η` or `U′(θ) = 0`.

**Formalization Note** `𝒬(θ) = ∫_θ^θ̄ Q dF` is `cumAlloc`; `U′` is the right derivative. -/
theorem lemma_6 (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (η α : ℝ) (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (Q U : ℝ → ℝ) (hopt : IsOptimal D η α n k Q U)
    (θ : ℝ) (hθ : θ ∈ Set.Icc D.lo D.hi)
    (hslack : cumAlloc D Q θ - cumAlloc D (QE D n k) θ < 0) :
    U θ = Q θ ∧
      (HasDerivWithinAt U η (Set.Ici θ) θ ∨ HasDerivWithinAt U 0 (Set.Ici θ) θ) := by sorry

end StratMisrep
