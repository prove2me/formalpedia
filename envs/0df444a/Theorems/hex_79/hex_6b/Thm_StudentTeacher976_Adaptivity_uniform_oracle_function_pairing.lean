-- Prove2me | Theorems.hex_79.hex_6b.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_pairing
-- name    : StudentTeacher976.Adaptivity.uniform_oracle_function_pairing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T12:22:35.914404+00:00
-- url     : https://prove2.me/theorems/796b7bf8-5020-5fc7-8b10-6893988ca9f2
-- title:
--   Pairing preserves the uniform oracle function class
-- statement:
--   For any hierarchy level $i$ and uniform functions $F,G\in\mathrm{FP}^{\Sigma_i^p}$, their pair is uniform in the same class:
--
--   $$x\longmapsto\langle F(x),G(x)\rangle\ \in\ \mathrm{FP}^{\Sigma_i^p}.$$
--
--   The functions may originally use different fixed oracle languages within $\Sigma_i^p$ and different global polynomial clocks. The resulting function has one fixed finite oracle program, one fixed oracle at that level and a polynomial clock valid on every word. Pair encoding is the published self-delimiting tuple encoding. This supports joint verification, preserved student state and Boolean combination in the source algorithms.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section1.2.1 pp6–7 deterministic oracle function conventions, Section3.1 p19 the implication verifier and p20 coordinate verification and witness normalization. Operational joint evaluation of same-level uniform computations used in these verifiers and student computations.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_oracle_function_pairing (i : ℕ) (F G : Word → Word) (hF : InFP i F) (hG : InFP i G) :
    InFP i (fun x => tup [F x,G x]) := by sorry
