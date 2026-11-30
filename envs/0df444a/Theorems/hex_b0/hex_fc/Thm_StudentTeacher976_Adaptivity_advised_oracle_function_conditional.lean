-- Prove2me | Theorems.hex_b0.hex_fc.Thm_StudentTeacher976_Adaptivity_advised_oracle_function_conditional
-- name    : StudentTeacher976.Adaptivity.advised_oracle_function_conditional
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T12:42:06.232374+00:00
-- url     : https://prove2.me/theorems/b0fcb202-3b2f-5c83-961a-fb0b44d9ea24
-- title:
--   Conditional computation preserves the advised oracle function class
-- statement:
--   At hierarchy level $i$, let $C,F,G$ be word functions in $\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$. Their conditional belongs to the same class:
--
--   $$x\longmapsto\begin{cases}F(x)&\operatorname{head}_{\mathrm{false}}(C(x))=\mathrm{true},\\G(x)&\text{otherwise}\end{cases}\quad\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}.$$
--
--   Each original function may use its own fixed oracle program and advice family. The resulting computation has one fixed hierarchy oracle, a global polynomial clock and one polynomially bounded advice word depending only on the original input length. An empty condition word is false, and branch outputs may be empty. This is the case-selection operation in the advice-based decision and finite-exception repair procedures.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp20–21 advice lookup, residual support and Algorithm1 acceptance cases; AppendixA pp39–40 finite initial-size handling. Operational case selection in the same deterministic oracle-advice class.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_oracle_function_conditional (i : ℕ) (C F G : Word → Word)
    (hC : InFPAdvice i C) (hF : InFPAdvice i F) (hG : InFPAdvice i G) :
    InFPAdvice i (fun x => if (C x).headD false then F x else G x) := by sorry
