-- Prove2me | Theorems.hex_8d.hex_c1.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_preprocess_solution
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.preprocess_solution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:00:11.478191+00:00
-- url     : https://prove2.me/theorems/8dc1de2b-ef2e-5984-99b6-7c7712ef6908
-- title:
--   Solutions of the preprocessed End-of-Line and Iter instances are original solutions (FGHS22 §4.1.1)
-- statement:
--   Let $I=(n,m,S,P,C)$ be an abstract instance of Either-Solution(End-of-Line, Iter), with $S(1)\neq1$. FGHS22 §4.1.1 preprocesses it as follows:
--   - keep an edge $v\to S(v)$ only if $P(S(v))=v$, giving $S'$;
--   - keep an edge $P(v)\to v$ only if $S(P(v))=v$, giving $P'$;
--   - replace $C$ by $C'(u)=u$ whenever $C(u)<u$.
--
--   Then:
--
--   1. every End-of-Line solution $v$ of the preprocessed graph is an End-of-Line solution of the original graph, in the sense that
--   $$P(S(v))\neq v\quad\text{or}\quad\big(S(P(v))\neq v\ \text{and}\ v\neq1\big).$$
--   Here a solution of the preprocessed graph means either $v=1$ without successor, or $v\neq1$ with exactly one of a successor and a predecessor.
--   2. every Iter solution $u$ of the preprocessed map ($C'(u)>u$ and $C'(C'(u))=C'(u)$) yields an Iter solution of $C$:
--   $$C(C(u))<C(u)\quad\text{or}\quad\big(u<C(u)\ \text{and}\ C(C(u))=C(u)\big).$$
--   In the first case the node $C(u)$ is the solution, in the second the node $u$ is.
--
--   This is the step of FGHS22 §4.1.1 that justifies working with the consistent graph $S',P'$ and the monotone map $C'$ when building the gradient-descent instance.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Section 4.1.1 (preprocessing of the End-of-Line and Iter instances), p.33

import Mathlib
import Definitions.hex_5f.hex_43.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Construction

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

theorem preprocess_solution (I : AbsInst) (hS1 : I.S 1 ≠ 1) :
    (∀ v, I.SolV v → I.P (I.S v) ≠ v ∨ (I.S (I.P v) ≠ v ∧ v ≠ 1)) ∧
    (∀ u, I.SolIter u → I.C (I.C u) < I.C u ∨ (u < I.C u ∧ I.C (I.C u) = I.C u)) := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS22
