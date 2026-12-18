-- Prove2me | Theorems.hex_b3.hex_31.Thm_BudgetWelfare_proposition_17_sgm_lattice
-- name    : BudgetWelfare.proposition_17_sgm_lattice
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:24:43.903975+00:00
-- url     : https://prove2.me/theorems/b3314d15-b5fe-5f51-a200-fafe0a83e4a2
-- title:
--   Proposition 17 — $\trianglerighteq_2$ is a lattice on symmetric generalized median mechanisms
-- statement:
--   **Proposition 17.** The dominance relation $\trianglerighteq_2$ forms a lattice among symmetric generalized median mechanisms: ordered by $B \le A$ iff $A \trianglerighteq_2 B$, it is reflexive, transitive and antisymmetric (mechanisms identified with their families of phantom vectors), and every two mechanisms have a least upper bound (a mechanism dominating both and dominated by every mechanism dominating both) and a greatest lower bound.
--
--   Differences from the source:
--   - encoding: "⊵₂ forms a lattice among symmetric generalized median mechanisms" → ⊵₂ is a partial order on SGM (phantom-vector families) with binary least upper bounds and greatest lower bounds, B ≤ A iff A ⊵₂ B; reason: the definition of a lattice as a partially ordered set with binary joins and meets; the paper identifies mechanisms with their phantom vectors (B.7) and orients the join as the higher-welfare mechanism
--   - encoding: phantom vectors F_n for n ∈ ℕ = {1, 2, …} → f n : Fin (n+1) → ℝ for all n : ℕ, the n = 0 component forced to 1/2 by symmetry; reason: the extra component carries no information, so antisymmetry and the lattice operations are unaffected
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Proposition 17, p. 47 (PDF p. 48)

import Mathlib
import Definitions.hex_91.hex_6a.Def_BudgetWelfare_SymmetricGeneralizedMedian

namespace BudgetWelfare

/-- **Proposition 17** (arXiv:2602.23027v2, p. 47, PDF p. 48): the dominance relation `⊵₂` forms a
lattice among symmetric generalized median mechanisms.

Order `B ≤ A` iff `A ⊵₂ B`: `⊵₂` is reflexive, transitive and antisymmetric on symmetric
generalized median mechanisms (identified with their phantom families), and every two of them
have a least upper bound (a `⊵₂`-least mechanism dominating both) and a greatest lower bound
(a `⊵₂`-greatest mechanism dominated by both). -/
theorem proposition_17_sgm_lattice :
    (∀ A : SGM, SGMDominates2 A A) ∧
    (∀ A B C : SGM, SGMDominates2 A B → SGMDominates2 B C → SGMDominates2 A C) ∧
    (∀ A B : SGM, SGMDominates2 A B → SGMDominates2 B A → A = B) ∧
    (∀ A B : SGM, ∃ J : SGM, SGMDominates2 J A ∧ SGMDominates2 J B ∧
      ∀ K : SGM, SGMDominates2 K A → SGMDominates2 K B → SGMDominates2 K J) ∧
    (∀ A B : SGM, ∃ M : SGM, SGMDominates2 A M ∧ SGMDominates2 B M ∧
      ∀ K : SGM, SGMDominates2 A K → SGMDominates2 B K → SGMDominates2 M K) := by sorry

end BudgetWelfare
