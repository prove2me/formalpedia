-- Prove2me | Theorems.hex_4c.hex_19.Thm_ProperEqExtensive_T57_theorem_5_7_one_player
-- name    : ProperEqExtensive.T57.theorem_5_7_one_player
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:39:18.754433+00:00
-- url     : https://prove2.me/theorems/4c194c28-d88b-56f0-9960-c844fcfd867f
-- title:
--   Theorem 5.7 for one-player games: FIXP$_a$, PPAD, PLS and CLS membership
-- statement:
--   This is Theorem 5.7 of the source, all four membership clauses, specialized to one-player extensive-form games.
--
--   For one-player games ($n=1$) in sequence form:
--
--   1. computing a $\delta$-near normal-form proper equilibrium is in FIXP$_a$;
--   2. computing an exact rational normal-form proper equilibrium is in PPAD;
--   3. computing a $\delta$-near normal-form proper equilibrium is in PLS;
--   4. computing a $\delta$-near normal-form proper equilibrium is in CLS.
--
--   Here membership in a class means, as in Definitions 2.7–2.8 and Remark 2.9, that the search problem is total and polynomial-time reduces to the class's complete problem (fixed points of algebraic circuits, End-of-Line, Local-Opt and Continuous-Local-Opt, respectively).
--
--   In the one-player case all four clauses hold for a simple reason: a proper equilibrium can be computed exactly in polynomial time. The utility vector $u$ does not depend on the strategy. Every optimal solution of the linear program $\max\{\langle u,x\rangle : x\in X\}$ over the sequence-form polytope puts mass only on sequences $\sigma$ with $u^*(\sigma)=u^*(\varnothing)$, and every such strategy is a normal-form proper equilibrium by Theorem 4.2. A polynomial-time solver gives membership in every class. In the source, by contrast, the multi-player clauses are the substance of Theorem 5.7.
--
--   **Formalization Note** `nearPEProblem C` and `exactPEProblem C` are the near and exact proper-equilibrium search problems restricted to games satisfying `C`. Here `C` is `Γ.n = 1`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7 (PDF p. 18), LP (3) (PDF p. 9), Theorem 4.2 (PDF p. 12), Definitions 2.7-2.8 and Remark 2.9 (PDF p. 8).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.T57

open ProperEqExtensive

theorem theorem_5_7_one_player :
    InFIXPa (nearPEProblem fun Γ => Γ.n = 1) ∧
    InPPAD (exactPEProblem fun Γ => Γ.n = 1) ∧
    InPLS (nearPEProblem fun Γ => Γ.n = 1) ∧
    InCLS (nearPEProblem fun Γ => Γ.n = 1) := by sorry

end ProperEqExtensive.T57
