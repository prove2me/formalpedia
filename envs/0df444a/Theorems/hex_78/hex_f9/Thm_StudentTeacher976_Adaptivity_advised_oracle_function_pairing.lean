-- Prove2me | Theorems.hex_78.hex_f9.Thm_StudentTeacher976_Adaptivity_advised_oracle_function_pairing
-- name    : StudentTeacher976.Adaptivity.advised_oracle_function_pairing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T12:25:16.282201+00:00
-- url     : https://prove2.me/theorems/78f95684-b6ac-5f51-a8cd-c40cf0b95af7
-- title:
--   Pairing advised oracle functions at the original input length
-- statement:
--   Let $i\ge0$ and let $F,G\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$ be advised string functions. Their paired output belongs to the same class:
--
--   $$x\longmapsto\langle F(x),G(x)\rangle\ \in\ \mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}.$$
--
--   Each original function may have its own fixed oracle program and advice family. The resulting program uses one fixed hierarchy oracle and a global polynomial clock. Its advice is one word per original input length. In the construction, if the original advice bounds are $p(n)$ and $q(n)$, the encoded pair of those advice words has length at most $2p(n)+2q(n)+4$. No computability of the advice families is assumed.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp20–21 advice construction and Algorithm1 combining lookup and simulation; Theorem1.4 p7 deterministic polynomial-advice class. Operational joint evaluation using advice for the same original input length.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_oracle_function_pairing (i : ℕ) (F G : Word → Word) (hF : InFPAdvice i F) (hG : InFPAdvice i G) :
    InFPAdvice i (fun x => tup [F x,G x]) := by sorry
