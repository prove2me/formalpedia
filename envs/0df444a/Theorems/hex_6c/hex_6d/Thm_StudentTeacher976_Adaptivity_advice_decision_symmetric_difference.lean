-- Prove2me | Theorems.hex_6c.hex_6d.Thm_StudentTeacher976_Adaptivity_advice_decision_symmetric_difference
-- name    : StudentTeacher976.Adaptivity.advice_decision_symmetric_difference
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T11:17:54.665778+00:00
-- url     : https://prove2.me/theorems/6c6d8ed1-bf96-51de-928c-2f009292d2f6
-- title:
--   Polynomial-advice decision classes are closed under symmetric difference
-- statement:
--   For every hierarchy level $i$, if languages $L$ and $K$ have deterministic polynomial-time decision programs with fixed $\Sigma_i^p$ oracles and polynomial advice, then so does their symmetric difference:
--
--   $$L,K\in\Delta_{i+1}^p/\mathrm{poly}\quad\Longrightarrow\quad
--   (L\setminus K)\cup(K\setminus L)\in\Delta_{i+1}^p/\mathrm{poly}.$$
--
--   The resulting decision is the exclusive-or of the two original decision bits. Its program, oracle and polynomial advice bound are fixed before all inputs; its advice depends only on the input length. This is the language-level operation used to correct a baseline decision by an advice-decidable error set.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p21 Algorithm1 advice lookup combined with simulation; Theorem1.4 p7 deterministic oracle decision with polynomial advice. Standard same-level Boolean closure supporting the mission polynomial-exception correction step.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.advice_decision_symmetric_difference (i : ℕ) (L K : Language) (hL : L∈DeltaPoly i) (hK : K∈DeltaPoly i) :
    ((L \ K) ∪ (K \ L))∈DeltaPoly i := by sorry
