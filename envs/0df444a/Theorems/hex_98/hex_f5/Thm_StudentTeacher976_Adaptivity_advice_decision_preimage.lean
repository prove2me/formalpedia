-- Prove2me | Theorems.hex_98.hex_f5.Thm_StudentTeacher976_Adaptivity_advice_decision_preimage
-- name    : StudentTeacher976.Adaptivity.advice_decision_preimage
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T11:24:30.386994+00:00
-- url     : https://prove2.me/theorems/98f5e2c9-4a3d-5362-b71d-1221d538ba2e
-- title:
--   Advised input transformations preserve the oracle advice decision class
-- statement:
--   Let $L$ have a deterministic polynomial-time decision procedure with a fixed $\Sigma_i^p$ oracle and polynomial advice, and let $F$ be a word-valued function in the corresponding advised function class. Then the inverse image of $L$ under $F$ belongs to the same advised decision class:
--
--   $$L\in\Delta_{i+1}^p/\mathrm{poly},\quad F\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}
--   \quad\Longrightarrow\quad \{x:F(x)\in L\}\in\Delta_{i+1}^p/\mathrm{poly}.$$
--
--   The resulting advice depends only on the original input length, even when the lengths of $F(x)$ vary among inputs of that length. This is a decision-class closure statement; it does not preserve a Student–Teacher round budget evaluated at a changed raw input length.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Theorem1.4 p7 deterministic oracle computation with polynomial advice, Section3.1 pp20–21 Algorithm1 decision simulation and AppendixA pp39–40 input-size conversion. Standard decision-class inverse-image closure supporting these composed advised computations; game-round resources are not transported by this lemma.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advice_decision_preimage (i : ℕ) (L : Language) (hL : L∈DeltaPoly i)
    (F : Word → Word) (hF : InFPAdvice i F) :
    {x | F x∈L}∈DeltaPoly i := by sorry
