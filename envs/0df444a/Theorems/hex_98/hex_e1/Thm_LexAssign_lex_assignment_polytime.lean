-- Prove2me | Theorems.hex_98.hex_e1.Thm_LexAssign_lex_assignment_polytime
-- name    : LexAssign.lex_assignment_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:44:51.274793+00:00
-- url     : https://prove2.me/theorems/98e13aa2-6bdd-53f9-a8ea-a7c073cb490c
-- title:
--   Lexicographic assignment with forbidden pairs is polynomial-time computable
-- statement:
--   **Lexicographic maximum-weight assignment with forbidden pairs is polynomial-time computable.**
--
--   Let $N \ge 0$. The input is an $N\times N$ table of pairs $(w_{ij}, c_{ij})$:
--   - the primary weight $w_{ij}$ is either a rational number or the symbol $\bot$, which marks the pair $(i,j)$ as forbidden;
--   - the secondary weight $c_{ij}$ is a natural number.
--
--   A permutation $\tau$ of $[N]$ is *feasible* if $w_{i\,\tau(i)} \neq \bot$ for every $i$. For a feasible $\tau$, write
--   $$W(\tau)=\sum_i w_{i\,\tau(i)}, \qquad C(\tau)=\sum_i c_{i\,\tau(i)}.$$
--
--   There is a function $\mathrm{solve}$, computable in time polynomial in the binary encoding of the table, with the following property. Whenever a feasible permutation exists, $\mathrm{solve}$ outputs $[\sigma(0),\dots,\sigma(N-1)]$ for some feasible permutation $\sigma$ that is lexicographically optimal: for every feasible $\tau$,
--   $$
--   W(\tau) < W(\sigma) \quad\text{or}\quad \bigl(W(\tau) = W(\sigma) \ \text{and}\ C(\tau) \le C(\sigma)\bigr).
--   $$
--
--   This is the matching primitive behind the iterative-matching algorithms of the source. Every round there maximizes a total utility and breaks ties by the number of items allocated, and assignments that are not allowed are excluded. A forbidden entry encodes a disallowed assignment, and the secondary weight encodes the tie-break.
--
--   **Formalization Note** Forbidden entries are `none : Option ℚ`. Rationals are encoded in binary (`Encoding.encRat`), and the secondary weights and the output indices in unary.
-- source:
--   arXiv:2511.04891v2 (Aziz, Lu, Mackenzie, Suzuki), p. 9 'Polynomial-Time Computation' (proof of Proposition 2.7) and Section 4 (iterative maximum-weight matchings with tie-breaking, e.g. Equation (3)); reduction of lexicographic objectives and forbidden edges to a single maximum-weight assignment (standard perturbation argument).

import Mathlib
import Definitions.hex_87.hex_2c.Def_BuhaiPapers_Background_Encoding
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair
import Definitions.hex_b2.hex_86.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Option
import Definitions.hex_07.hex_e0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Unary

open Turing.MultiTapeTM

namespace LexAssign

theorem lex_assignment_polytime :
    ∃ solve : List (List (Option ℚ × ℕ)) → List ℕ,
      ComputableInPolyTime solve (encList (encList (encPair (encOption Encoding.encRat) encUnary)))
        (encList encUnary) ∧
      ∀ (N : ℕ) (w : Fin N → Fin N → Option ℚ) (c : Fin N → Fin N → ℕ),
        (∃ τ : Equiv.Perm (Fin N), ∀ i, (w i (τ i)).isSome) →
        ∃ σ : Equiv.Perm (Fin N),
          solve (List.ofFn fun i => List.ofFn fun j => (w i j, c i j)) =
            List.ofFn (fun i => (σ i : ℕ)) ∧
          (∀ i, (w i (σ i)).isSome) ∧
          ∀ τ : Equiv.Perm (Fin N), (∀ i, (w i (τ i)).isSome) →
            ∑ i, (w i (τ i)).getD 0 < ∑ i, (w i (σ i)).getD 0 ∨
            (∑ i, (w i (τ i)).getD 0 = ∑ i, (w i (σ i)).getD 0 ∧
              ∑ i, c i (τ i) ≤ ∑ i, c i (σ i)) := by sorry

end LexAssign
