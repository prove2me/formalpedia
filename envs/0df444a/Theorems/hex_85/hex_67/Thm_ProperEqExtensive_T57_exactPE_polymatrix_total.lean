-- Prove2me | Theorems.hex_85.hex_67.Thm_ProperEqExtensive_T57_exactPE_polymatrix_total
-- name    : ProperEqExtensive.T57.exactPE_polymatrix_total
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:24:58.391601+00:00
-- url     : https://prove2.me/theorems/8567b7a5-287b-52ea-aa43-ec432dc33270
-- title:
--   Theorem 5.7 (totality): polymatrix extensive-form games have rational proper equilibria
-- statement:
--   The search problem of computing an exact normal-form proper equilibrium of a polymatrix extensive-form game (each $u_i(x_i,x_{-i}) = \sum_{j\ne i} x_i^\top A_{ij} x_j$ on the sequence-form polytopes) is total: every polymatrix extensive-form game $\Gamma$ with rational payoffs has a normal-form proper equilibrium all of whose coordinates are rational.
--
--   This is the totality requirement in clause (2) of Theorem 5.7; in the paper it follows because a limit solution of the parametric LCP of Lemma 5.5 is obtained from a complementary basis that is stable for all small $\varepsilon$ (Lemma 5.3).
--
--   **Formalization Note** Search problems, reductions and the classes are those of the mission's definition files: a reduction is a pair of polynomial-time (one-tape Turing machine) maps $P$, $P'$ such that $P'(x,y)$ is a solution of $x$ whenever $y$ is a solution of $P(x)$; no efficient verification of solutions is required (Remark 2.9).
-- source:
--   arXiv:2602.10096v1 (Brian Hu Zhang et al., The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7 (2), p. 15 (PDF p. 17), proof via Lemmas 5.3-5.5, pp. 13-15

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.T57

open ProperEqExtensive

theorem exactPE_polymatrix_total : (exactPEProblem EFG.IsPolymatrix).Total := by sorry

end ProperEqExtensive.T57
