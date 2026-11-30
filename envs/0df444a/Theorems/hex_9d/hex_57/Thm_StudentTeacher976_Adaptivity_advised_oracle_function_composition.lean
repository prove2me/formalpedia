-- Prove2me | Theorems.hex_9d.hex_57.Thm_StudentTeacher976_Adaptivity_advised_oracle_function_composition
-- name    : StudentTeacher976.Adaptivity.advised_oracle_function_composition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:28:05.06214+00:00
-- url     : https://prove2.me/theorems/9d579d9b-5c7f-5220-93da-cc2b20d68b59
-- title:
--   Composition with polynomial advice preserves $\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$
-- statement:
--   For every hierarchy level $i\ge0$ and word functions $f,g$, polynomial-time oracle computation with length-uniform polynomial advice is closed under composition:
--
--   $$
--   f,g\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}
--   \quad\Longrightarrow\quad
--   (x\mapsto g(f(x)))\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}.
--   $$
--
--   Each initial function has a fixed oracle program, a globally polynomial clock, and one polynomially bounded advice word for each input length. Advice need not be computable. The conclusion has the same form: its advice depends only on the original input length, even though the length of $f(x)$ may vary between inputs of that length. The two initial fixed oracle languages may differ.
--
--   This closure is used when composing the advice-bearing simulators and presentation translators in the mission. It requires bundling advice for every possible intermediate length under one polynomial bound; using only the advice at the particular length of $f(x)$ would not satisfy the conclusion.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Theorem1.4 p.7, length-uniform polynomial-advice decision assumption; §3.1 pp.20–21, the polynomial advice construction and Algorithm1; AppendixA pp.39–40 uniform size conversion. Operational composition closure of these fixed-machine, polynomial-advice interfaces. Underlying polynomial-clock substitution: Gottesman, CMSC858L Spring2023 Lecture9, https://www.cs.umd.edu/class/spring2023/cmsc858L/Notes-lecture9.pdf, §9.4 p.4.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_oracle_function_composition
    (i : ℕ) (f g : Word → Word)
    (hf : InFPAdvice i f) (hg : InFPAdvice i g) :
    InFPAdvice i (fun x => g (f x)) := by sorry
