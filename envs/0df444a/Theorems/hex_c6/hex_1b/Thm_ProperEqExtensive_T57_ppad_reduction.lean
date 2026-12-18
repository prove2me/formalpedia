-- Prove2me | Theorems.hex_c6.hex_1b.Thm_ProperEqExtensive_T57_ppad_reduction
-- name    : ProperEqExtensive.T57.ppad_reduction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:25:14.466119+00:00
-- url     : https://prove2.me/theorems/c61b9174-56c1-5967-8f22-bd932d1c89ab
-- title:
--   Theorem 5.7 (2): exact proper equilibria of polymatrix extensive-form games reduce to PPAD
-- statement:
--   The problem of computing an exact (rational) normal-form proper equilibrium of a polymatrix extensive-form game polynomial-time reduces to the PPAD problem of Definition 2.8: from $\Gamma$ one computes in polynomial time a piecewise-linear arithmetic circuit $f : [0,1]^n \to [0,1]^n$, and from every exact rational fixed point of $f$ one computes in polynomial time a rational normal-form proper equilibrium of $\Gamma$.
--
--   Together with totality this is clause (2) of Theorem 5.7.
--
--   **Formalization Note** Search problems, reductions and the classes are those of the mission's definition files: a reduction is a pair of polynomial-time (one-tape Turing machine) maps $P$, $P'$ such that $P'(x,y)$ is a solution of $x$ whenever $y$ is a solution of $P(x)$; no efficient verification of solutions is required (Remark 2.9).
-- source:
--   arXiv:2602.10096v1 (Brian Hu Zhang et al., The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7 (2), p. 15 (PDF p. 17); proof: Lemmas 5.3-5.5, pp. 13-15

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.T57

open ProperEqExtensive

theorem ppad_reduction : SearchReduces (exactPEProblem EFG.IsPolymatrix) ppadProblem := by sorry

end ProperEqExtensive.T57
