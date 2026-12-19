-- Prove2me | Theorems.hex_ce.hex_c2.Thm_ProperEqExtensive_T57_cls_reduction
-- name    : ProperEqExtensive.T57.cls_reduction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:24:58.152227+00:00
-- url     : https://prove2.me/theorems/cec28b64-54c2-5e3c-a111-58dc404b9a1f
-- title:
--   Theorem 5.7 (4): near proper equilibria of polymatrix potential games reduce to Continuous-LocalOpt (CLS)
-- statement:
--   The problem of computing a $\delta$-near normal-form proper equilibrium of an extensive-form game that is both polymatrix and potential polynomial-time reduces to Continuous-LocalOpt: from $(\Gamma,\delta)$ one computes in polynomial time rationals $\varepsilon, L > 0$ and piecewise-linear circuits $p : [0,1]^n \to [0,1]$, $g : [0,1]^n \to [0,1]^n$, and from every solution (a point $x$ with $p(g(x)) \ge p(x) - \varepsilon$, or a violation of $L$-Lipschitzness) one computes in polynomial time a rational profile within distance $\delta$ of a normal-form proper equilibrium.
--
--   Together with totality this is clause (4) of Theorem 5.7.
--
--   **Formalization Note** Search problems, reductions and the classes are those of the mission's definition files: a reduction is a pair of polynomial-time (one-tape Turing machine) maps $P$, $P'$ such that $P'(x,y)$ is a solution of $x$ whenever $y$ is a solution of $P(x)$; no efficient verification of solutions is required (Remark 2.9).
-- source:
--   arXiv:2602.10096v1 (Brian Hu Zhang et al., The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7 (4), p. 15 (PDF p. 17); proof: clauses (2), (3) and Fearnley et al. (2023)

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.T57

open ProperEqExtensive

theorem cls_reduction :
    SearchReduces (nearPEProblem fun Γ => Γ.IsPolymatrix ∧ Γ.IsPotential) contLocalOptProblem := by sorry

end ProperEqExtensive.T57
