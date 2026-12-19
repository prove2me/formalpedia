-- Prove2me | Theorems.hex_a9.hex_72.Thm_ChoresWMMS_gap_lp_solve_polytime
-- name    : ChoresWMMS.gap_lp_solve_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:18:09.099944+00:00
-- url     : https://prove2.me/theorems/a972ccb4-18d5-5898-8602-fe3d253290ac
-- title:
--   Polytime solver for the App. A.2 assignment LP (outputs a rational feasible point)
-- statement:
--   Polynomial-time solvability of the assignment LP of Appendix A.2 (Theorem 2's algorithm), in the encoding of `ChoresWMMS_Complexity`.
--
--   There is a function $S$ on bit strings, polynomial-time computable on Cook's one-tape Turing machine, with the following property. Let $I$ be a rational instance with agents $1,\dots,n$ and items $e_1,\dots,e_m$, and let $T_1,\dots,T_n$ be rational thresholds. Suppose the system
--   $$
--   x_{ij}\ge0,\qquad \sum_{i}x_{ij}=1,\qquad x_{ij}>0\Rightarrow v_i(e_j)\le T_i,\qquad \sum_j v_i(e_j)x_{ij}\le T_i
--   $$
--   has a rational solution. Then $S$ appends to its input $\langle I\rangle\langle T_1\rangle\cdots\langle T_n\rangle$ the codes $\langle x_{11}\rangle\cdots\langle x_{1m}\rangle\cdots\langle x_{nm}\rangle$ of some rational solution $x$.
--
--   This is the step "we can find a basic feasible solution to this program ... in polynomial time" of Appendix A.2. It is an instance of polynomial-time linear programming (ellipsoid or interior-point methods), since the support condition is the linear constraint $x_{ij}=0$ on forbidden pairs. By [the rationality lemma](p2m:theorem/79c159b8-1765-545e-9e48-70f35b38e6aa), real feasibility already implies rational feasibility.
--
--   **Formalization Note** The output echoes the input and then lists $x$ row by row in `encRat` codes. Polynomial time is `CookPvsNP.PolyTimeComputable` on `List Bool`.
-- source:
--   arXiv:2510.06581v2, Appendix A.2 (pp. 29-30): 'we can find a basic feasible solution to this program and get an alpha-WMMS fractional allocation in polynomial time'.

import Definitions.hex_21.hex_44.Def_ChoresWMMS_Complexity

namespace ChoresWMMS

open RatInstance

theorem gap_lp_solve_polytime :
    ∃ S : List Bool → List Bool, CookPvsNP.PolyTimeComputable S ∧
      ∀ (I : RatInstance) (T : Fin (I.nPred + 1) → ℚ),
        (∃ x : Fin (I.nPred + 1) → Fin I.m → ℚ, (∀ i j, 0 ≤ x i j) ∧ (∀ j, ∑ i, x i j = 1) ∧
          (∀ i j, 0 < x i j → I.v i j ≤ T i) ∧ (∀ i, ∑ j, I.v i j * x i j ≤ T i)) →
        ∃ x : Fin (I.nPred + 1) → Fin I.m → ℚ, (∀ i j, 0 ≤ x i j) ∧ (∀ j, ∑ i, x i j = 1) ∧
          (∀ i j, 0 < x i j → I.v i j ≤ T i) ∧ (∀ i, ∑ j, I.v i j * x i j ≤ T i) ∧
          S (I.code ++ (List.finRange (I.nPred + 1)).flatMap (fun i => encRat (T i))) =
            I.code ++ (List.finRange (I.nPred + 1)).flatMap (fun i => encRat (T i)) ++
              (List.finRange (I.nPred + 1)).flatMap
                (fun i => (List.finRange I.m).flatMap (fun j => encRat (x i j))) := by sorry

end ChoresWMMS
