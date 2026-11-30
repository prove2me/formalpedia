-- Prove2me | Theorems.hex_c0.hex_65.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_conditional
-- name    : StudentTeacher976.Adaptivity.uniform_oracle_function_conditional
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T12:39:41.570142+00:00
-- url     : https://prove2.me/theorems/c0655677-968a-564f-8208-cca8540dbb44
-- title:
--   Uniform oracle functions are closed under conditional computation
-- statement:
--   At any hierarchy level $i$, uniform oracle word functions are closed under conditional computation. If $C,F,G\in\mathrm{FP}^{\Sigma_i^p}$, then
--
--   $$x\longmapsto\begin{cases}F(x)&\text{if the first bit of }C(x)\text{ is true},\\G(x)&\text{otherwise}\end{cases}\quad\in\mathrm{FP}^{\Sigma_i^p}.$$
--
--   An empty condition output is read as false. The condition and branches may use different fixed oracles in the same hierarchy level. The result has one fixed finite oracle program, one fixed same-level oracle and a global polynomial clock on every word. This is the branching operation used for guarded verifier predicates and case distinctions in student simulation.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section1.2.1 pp6–7 deterministic oracle conventions; Section3.1 p19 implication verifier, pp20–21 witness validation and Algorithm1 acceptance cases; AppendixA pp39–40 size-conversion cases. Operational conditional computation supporting these procedures.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_oracle_function_conditional (i : ℕ) (C F G : Word → Word)
    (hC : InFP i C) (hF : InFP i F) (hG : InFP i G) :
    InFP i (fun x => if (C x).headD false then F x else G x) := by sorry
