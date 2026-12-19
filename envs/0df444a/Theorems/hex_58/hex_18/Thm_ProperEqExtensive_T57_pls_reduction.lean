-- Prove2me | Theorems.hex_58.hex_18.Thm_ProperEqExtensive_T57_pls_reduction
-- name    : ProperEqExtensive.T57.pls_reduction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:25:09.037291+00:00
-- url     : https://prove2.me/theorems/5818cdf5-7f66-58a9-9eac-1c851cde59ad
-- title:
--   Theorem 5.7 (3): near proper equilibria of potential extensive-form games reduce to LocalOpt (PLS)
-- statement:
--   The problem of computing a $\delta$-near normal-form proper equilibrium of an extensive-form potential game (some $\Phi$ on pure profiles with $u_i(a,s_{-i}) - u_i(s) = \Phi(a,s_{-i}) - \Phi(s)$) polynomial-time reduces to LocalOpt: from $(\Gamma,\delta)$ one computes in polynomial time Boolean circuits $S, V : \{0,1\}^n \to \{0,1\}^n$, and from every $v$ with $V(S(v)) \ge V(v)$ one computes in polynomial time a rational profile within distance $\delta$ of a normal-form proper equilibrium.
--
--   Together with totality this is clause (3) of Theorem 5.7.
--
--   **Formalization Note** Search problems, reductions and the classes are those of the mission's definition files: a reduction is a pair of polynomial-time (one-tape Turing machine) maps $P$, $P'$ such that $P'(x,y)$ is a solution of $x$ whenever $y$ is a solution of $P(x)$; no efficient verification of solutions is required (Remark 2.9).
-- source:
--   arXiv:2602.10096v1 (Brian Hu Zhang et al., The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7 (3), p. 15 (PDF p. 17); proof: Lemma 5.4 and the framework of Anagnostides et al. (2025)

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.T57

open ProperEqExtensive

theorem pls_reduction : SearchReduces (nearPEProblem EFG.IsPotential) localOptProblem := by sorry

end ProperEqExtensive.T57
