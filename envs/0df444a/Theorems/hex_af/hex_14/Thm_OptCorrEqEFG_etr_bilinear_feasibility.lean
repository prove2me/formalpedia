-- Prove2me | Theorems.hex_af.hex_14.Thm_OptCorrEqEFG_etr_bilinear_feasibility
-- name    : OptCorrEqEFG.etr_bilinear_feasibility
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:24:17.561806+00:00
-- url     : https://prove2.me/theorems/af14cf31-17f2-58fc-897a-96de3ccc176e
-- title:
--   Existential-real hardness of bilinear feasibility on two simplices
-- statement:
--   The existential theory of the reals reduces in polynomial time to feasibility of a finite system of homogeneous bilinear equations with integer coefficients over two probability simplices:
--   $$
--   \mathsf{ETR}\le_p\{S:\exists x,y\in\Delta,\quad x^\top A_t y=0\text{ for every }t\}.
--   $$
--   Both the number of variables and the number of equations may vary. This uses the ordinary decision version of Proposition 2.
-- source:
--   Berthelsen and Hansen, On the Computational Complexity of Decision Problems about Multi-Player Nash Equilibria, https://arxiv.org/abs/2001.05196, Proposition 2, Definition 1, Lemma 1, Proposition 3 and Theorem 2, pp. 6–8.

import Definitions.hex_7b.hex_ce.Def_OptCorrEqEFG_BilinearGame
import Definitions.hex_b9.hex_11.Def_QuasiStrictNE_Supplement_ERComplete
open OptCorrEqEFG.BilinearGame ApproxPolySatCH.Main.Supplement

theorem OptCorrEqEFG.etr_bilinear_feasibility :
    CookPvsNP.PolyReducible ETRLanguage language := by sorry
