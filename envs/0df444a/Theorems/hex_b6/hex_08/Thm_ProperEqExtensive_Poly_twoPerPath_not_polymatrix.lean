-- Prove2me | Theorems.hex_b6.hex_08.Thm_ProperEqExtensive_Poly_twoPerPath_not_polymatrix
-- name    : ProperEqExtensive.Poly.twoPerPath_not_polymatrix
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:32:01.780124+00:00
-- url     : https://prove2.me/theorems/b608bcdd-42f3-5034-afd0-9b0231622bfc
-- title:
--   Two players per path does not imply polymatrix
-- statement:
--   The sufficient condition for polymatrix games stated on p. 14 of the source fails for three or more players.
--
--   The source says that a game is polymatrix "in particular … if each root-to-leaf path contains only decision points for at most two players". This theorem shows the claim is false. There is a three-player extensive-form game $\Gamma$ in which every leaf term involves non-trivial sequences of at most two players, i.e.
--
--   $$\bigl|\{\, j : \sigma_j(z) \neq \varnothing \,\}\bigr| \le 2 \quad\text{for every leaf } z,$$
--
--   and yet $\Gamma$ is not polymatrix: some player's utility is not of the form $u_i(x)=\sum_{j\ne i}x_i^\top A_{ij}x_j$ on the product of the sequence-form polytopes.
--
--   In the example, players $1$ and $2$ each choose between two actions $a,b$, and player $3$ receives payoff $1$ exactly when both choose $a$. Then $u_3(x)=x_1[a]\,x_2[a]$ is not affine in $(x_1,x_2)$. The correct sufficient condition requires the at most two players on each path to include the payoff recipient. In particular, every two-player game is polymatrix.
--
--   **Formalization Note** A leaf is represented by a term of `EFG.terms`; a player has no decision on the path to a leaf when its sequence there is the root (empty) sequence.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), p. 14 (PDF p. 16), remark after Lemma 5.4: 'In particular, this holds if each root-to-leaf path contains only decision points for at most two players.' (counterexample)

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Poly

open ProperEqExtensive

theorem twoPerPath_not_polymatrix : ∃ Γ : EFG, (∀ t ∈ Γ.terms, (Finset.univ.filter (fun j => t.seq j ≠ (Γ.T j).root)).card ≤ 2) ∧ ¬ Γ.IsPolymatrix := by sorry

end ProperEqExtensive.Poly
