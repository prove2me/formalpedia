-- Prove2me | Theorems.hex_bc.hex_8b.Thm_RecGaussColoring_Main_DN_two_color_none
-- name    : RecGaussColoring.Main.DN.two_color_none
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:02:31.486846+00:00
-- url     : https://prove2.me/theorems/bc8bf602-805c-4345-aebe-dbc61d0bca5e
-- title:
--   The BFS parity colouring detects bipartiteness
-- statement:
--   Let $W$ be a vertex set of the graph $G$. If the component-wise parity-of-BFS-distance colouring of $G[W]$ is not proper (`twoColorSide W = none`), then $G[W]$ is not bipartite: there is no set $A$ such that both $A$ and $W\setminus A$ are independent.
--
--   This is the completeness half of the bipartiteness test used by Blum's multichromatic test.
-- source:
--   Standard (breadth-first search 2-colouring); used in A. Blum, New approximation algorithms for graph coloring, J. ACM 41(3) (1994), author version cs.cmu.edu/~avrim/Papers/coloring_worstcase.pdf, Corollary 4

import Definitions.hex_b0.hex_23.Def_RecGaussColoring_Main_DN_Alg

open scoped Classical
noncomputable section

namespace RecGaussColoring.Main.DN

open RecGaussColoring.Main

theorem two_color_none (I : Graph3) (W : Finset (Fin I.n)) (h : twoColorSide I W = none) :
    ¬ ∃ A : Finset (Fin I.n), Independent I A ∧ Independent I (W \ A) := by sorry

end RecGaussColoring.Main.DN
