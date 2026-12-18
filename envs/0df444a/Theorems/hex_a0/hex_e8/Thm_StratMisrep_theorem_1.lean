-- Prove2me | Theorems.hex_a0.hex_e8.Thm_StratMisrep_theorem_1
-- name    : StratMisrep.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:20.212524+00:00
-- url     : https://prove2.me/theorems/a0e8b63d-30dd-5b12-a424-32c9115e11bd
-- title:
--   Theorem 1 — the optimal contest partitions $\Theta$ into no-tension, no-effort and efficient intervals (corrected: types outside the intervals)
-- statement:
--   For every $\alpha \in (0,1)$ an optimal contest $(Q_\alpha, U_\alpha)$ of $(\hat P_\alpha)$ exists. Every optimal contest partitions the type space into countably many (possibly finitely many) disjoint non-empty open intervals $(\underline\theta^{(j)}, \bar\theta^{(j)}) \subseteq \Theta$, each of which belongs to exactly one of the following regions:
--   1. **No-tension:** $Q_\alpha(\theta) = U_\alpha(\theta) = Q_E(\theta)$ and $U_\alpha'(\theta) < \eta$ for every $\theta$ in the interval.
--   2. **No-effort:** $Q_\alpha(\theta) = U_\alpha(\theta)$ and $U_\alpha'(\theta) = \eta$ for every $\theta$ in the interval, and $\int_{\underline\theta^{(j)}}^{\bar\theta^{(j)}} Q_\alpha\, dF = \int_{\underline\theta^{(j)}}^{\bar\theta^{(j)}} Q_E\, dF$.
--   3. **Efficient:** $Q_\alpha(\theta) = Q_E(\theta) > U_\alpha(\theta)$ and $U_\alpha'(\theta) = \eta$ for every $\theta$ in the interval.
--
--   Every type outside the intervals is an endpoint of one of them, or satisfies $Q_\alpha(\theta) = U_\alpha(\theta) = Q_E(\theta)$ and lies in no open interval $(a, b) \subseteq \Theta$ that belongs to one of the three regions.
--
--   Differences from the source:
--   - correction: the intervals partition each agent's type space (every type outside them is a cutoff point, footnotes 8–9) → every type outside the intervals is an endpoint of one of them, or has Q_α(θ) = U_α(θ) = Q_E(θ) and lies in no open interval (a, b) ⊆ Θ belonging to one of the three regions; reason: as printed the theorem is false: n = 2, k = 1, a continuous density f ≤ η with f = η exactly on a fat Cantor set C; then Q = U = Q_E = F is optimal and every optimum equals it on (θ̲, θ̄) (it attains both first-best bounds E[θQ] ≤ E[θQ_E], E[U] ≤ E[Q_E]), its right derivative is η on C, so no point of C (uncountable, positive measure, empty interior) lies in a no-tension, no-effort or efficient interval; the types the correction lets lie outside the intervals are exactly such types: efficient, zero-effort, and contained in no region interval
--   - reading: the optimal mechanism is a contest that partitions … → an optimal solution of (P̂_α) exists, and every optimal solution has the partition; reason: the definite article asserts existence; the proof (p. 27) treats an arbitrary optimum
--   - encoding: intervals {(θ̲⁽ʲ⁾, θ̄⁽ʲ⁾)}_{j=1}^∞, finite partitions padded with degenerate intervals (footnote 8) → a countable set of pairs (a, b) with θ̲ ≤ a < b ≤ θ̄ and pairwise disjoint open intervals; reason: degenerate intervals are empty and carry no region condition; a countable set covers the finite and the infinite case
--   - reading: the optimal contest / (Q, U) is optimal → every optimal solution (Q, U) of (P̂_α) for the stated (n, k) (IsOptimal: admissible and objective ≥ that of every admissible pair); reason: Lemma 3 reduces the design problem to (P̂_α) (p. 10); the proofs treat an arbitrary optimum
--   - reading: (P̂_α): Q is monotone and feasible → Q : Θ → [0,1] monotone satisfying the cumulative constraint (ĉIF) for the Q_E of (n, k); reason: the paper uses (ĉIF) in every proof and states (p. 12, Lemma 5 quoted from Che et al. 2013) that for monotone symmetric allocations interim feasibility is equivalent to (ĉIF)
--   - reading: U′(θ) with footnote 7's convention (any subgradient, or the left and right derivative) → U′ ∈ [0, η] as U nondecreasing and η-Lipschitz on Θ; every pointwise statement about U′(θ) as one about the right derivative (HasDerivWithinAt U c (Ici θ) θ); reason: footnote 7 allows the one-sided derivatives; the right derivative is what the proofs use (p. 23, types θ′ ∈ (θ, s))
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Theorem 1, p. 11

import Mathlib
import Definitions.hex_a8.hex_04.Def_StratMisrep_Program
import Definitions.hex_7d.hex_48.Def_StratMisrep_Regions

namespace StratMisrep

/-- **Theorem 1** (arXiv:2603.04173v1, Theorem 1, p. 11; corrected: the types outside the
intervals). For every `α ∈ (0, 1)` an optimal contest `(Q_α, U_α)` of `(P̂_α)` exists, and every
optimal contest partitions the type space into countably many (possibly finitely many) disjoint
non-empty open intervals `(θ̲⁽ʲ⁾, θ̄⁽ʲ⁾) ⊆ Θ`, each belonging to exactly one of the no-tension,
no-effort and efficient regions; every type outside the intervals is an endpoint of one of them,
or has `Q_α(θ) = U_α(θ) = Q_E(θ)` and lies in no open interval `(a, b) ⊆ Θ` belonging to one of
the three regions.

**Formalization Note** The family of intervals is a countable set of pairs `(a, b)`. As printed
(every type outside the intervals is a cutoff point), the theorem is false: with `n = 2`, `k = 1`,
a continuous density `f ≤ η` with `f = η` exactly on a fat Cantor set `C`, the unique optimum
(up to the endpoints) is `Q = U = Q_E = F`, whose right derivative is `η` on `C`, so no point of
`C` lies in any of the three regions and `C` is uncountable of positive measure. The corrected
clause lets exactly such types (where `Q = U = Q_E` and no region interval contains the type)
lie outside the intervals. -/
theorem theorem_1 (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (η α : ℝ) (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ Q U : ℝ → ℝ, IsOptimal D η α n k Q U) ∧
      ∀ Q U : ℝ → ℝ, IsOptimal D η α n k Q U →
        ∃ I : Set (ℝ × ℝ), I.Countable ∧
          (∀ p ∈ I, D.lo ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ D.hi) ∧
          (∀ p ∈ I, ∀ p' ∈ I, p ≠ p' → Disjoint (Set.Ioo p.1 p.2) (Set.Ioo p'.1 p'.2)) ∧
          (∀ p ∈ I, ExactlyOneRegion D η n k Q U p.1 p.2) ∧
          ∀ θ ∈ Set.Icc D.lo D.hi,
            (∃ p ∈ I, θ ∈ Set.Ioo p.1 p.2) ∨ (∃ p ∈ I, θ = p.1 ∨ θ = p.2) ∨
              (Q θ = U θ ∧ U θ = QE D n k θ ∧
                ¬ ∃ a b : ℝ, D.lo ≤ a ∧ a < θ ∧ θ < b ∧ b ≤ D.hi ∧
                  (NoTension D η n k Q U a b ∨ NoEffort D η n k Q U a b ∨
                    Efficient D η n k Q U a b)) := by sorry

end StratMisrep
