-- Prove2me | Theorems.hex_53.hex_8e.Thm_AssignmentLP_max_weight_perm_polytime
-- name    : AssignmentLP.max_weight_perm_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:35:22.716095+00:00
-- url     : https://prove2.me/theorems/538ee121-0f49-51f4-b177-70cbfeac5c45
-- title:
--   Maximum-weight assignment is polynomial-time computable
-- statement:
--   **Maximum-weight perfect matching (assignment problem) is solvable in polynomial time, with rational weights in binary.**
--
--   Let $n \ge 0$ and let $w = (w_{ij})_{i,j \in [n]}$ be an $n \times n$ matrix of rational numbers, given as a list of rows, each entry encoded in binary (numerator and denominator). There is a function $\mathrm{solve}$, computable by a multi-tape Turing machine in time polynomial in the length of the encoded input, such that for every such matrix $w$ there is a permutation $\sigma$ of $[n]$ with
--
--   1. $\mathrm{solve}(w) = [\sigma(0), \sigma(1), \dots, \sigma(n-1)]$ (the output lists, for each row $i$, the column assigned to it, in unary), and
--   2. $\sigma$ is a maximum-weight assignment:
--   $$
--   \sum_{i} w_{i\,\tau(i)} \;\le\; \sum_{i} w_{i\,\sigma(i)} \qquad \text{for every permutation } \tau \text{ of } [n].
--   $$
--
--   This is the subroutine invoked in every round of the iterative-matching algorithms of the source (Algorithm 1 for Proposition 2.7 and the matching rounds behind Theorem 4.2): the source's polynomial-time claims rest on the fact that a maximum-weight matching on a complete bipartite graph with rational binary weights can be computed in polynomial time using exact rational arithmetic. Rectangular instances, forbidden edges and forced edges reduce to this square form by padding with zero-weight dummies and adding large penalties or bonuses.
--
--   **Formalization Note** Polynomial time is Complexitylib's `ComputableInPolyTime` with the platform's binary rational encoding `Encoding.encRat`, lists encoded by `encList`, and the output column indices encoded in unary (`encUnary`, polynomially bounded since each index is below $n$).
-- source:
--   arXiv:2511.04891v2 (Aziz, Lu, Mackenzie, Suzuki, Fair Division with Indivisible Goods, Chores, and Cake), p. 9, proof of Proposition 2.7, paragraph 'Polynomial-Time Computation' (maximum-weight matching computed in polynomial time with exact rational arithmetic); standard fact: the assignment LP has the Birkhoff polytope as feasible region, whose vertices are permutation matrices (Birkhoff–von Neumann; Mathlib `extremePoints_doublyStochastic`).

import Mathlib
import Definitions.hex_87.hex_2c.Def_BuhaiPapers_Background_Encoding
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_07.hex_e0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Unary

open Turing.MultiTapeTM

namespace AssignmentLP

theorem max_weight_perm_polytime :
    ∃ solve : List (List ℚ) → List ℕ,
      ComputableInPolyTime solve (encList (encList Encoding.encRat)) (encList encUnary) ∧
      ∀ (n : ℕ) (w : Fin n → Fin n → ℚ), ∃ σ : Equiv.Perm (Fin n),
        solve (List.ofFn fun i => List.ofFn (w i)) = List.ofFn (fun i => (σ i : ℕ)) ∧
        ∀ τ : Equiv.Perm (Fin n), ∑ i, w i (τ i) ≤ ∑ i, w i (σ i) := by sorry

end AssignmentLP
