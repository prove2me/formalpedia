-- Prove2me | Theorems.hex_8a.hex_20.Thm_StudentTeacher976_Adaptivity_witness_presentation_characterization
-- name    : StudentTeacher976.Adaptivity.witness_presentation_characterization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:07:46.551892+00:00
-- url     : https://prove2.me/theorems/8a20cd0f-97e6-5753-8c68-caa6436891e4
-- title:
--   Bounded $\Delta_{i+1}^p$ witness presentations characterize $\Sigma_{i+1}^p$
-- statement:
--   For every hierarchy level $i\ge0$ and language $L$ of finite binary words,
--
--   $$
--   L\in\Sigma_{i+1}^p\quad\Longleftrightarrow\quad
--   \exists b\in\mathbb N[X]\;\exists W\in\Delta_{i+1}^p\;
--   \forall x,\quad x\in L\Longleftrightarrow
--   \exists y\in\{0,1\}^{b(|x|)}\;W(x,y).
--   $$
--
--   Here the binary witness predicate is represented as a decision language on the fixed self-delimiting encoding of pairs. A single polynomial bounds the exact witness length before all inputs, and the predicate has one uniform deterministic polynomial-time oracle implementation. There is no totality or hardness assumption on $L$.
--
--   This identifies precisely the witness-presentation interface used for the auxiliary relation in §3.1 of the mission paper. In particular, it justifies applying hierarchy assumptions to languages obtained by bounded search over efficiently checkable witnesses.
-- source:
--   Sanjeev Arora and Boaz Barak, Computational Complexity: A Modern Approach, web draft 2007-01-08, Chapter 5, https://theory.cs.princeton.edu/complexity/phchap.pdf, §5.5 Theorem 5.15 and oracle-answer transcript proof, printed pp.98–99 (PDF pp.10–11). Deterministic bounded-time specialization, including the pure base level. Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions 1.1–1.2 pp.6–7 and §3.1 p.19, hierarchy and witness-computation interfaces.

import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
set_option autoImplicit false

theorem StudentTeacher976.Adaptivity.witness_presentation_characterization
    (i : ℕ) (L : StudentTeacher976.Adaptivity.Language) :
    Nonempty (StudentTeacher976.Adaptivity.WitnessPresentation i L) ↔
      L∈StudentTeacher976.Adaptivity.Sigma (i+1) := by sorry
