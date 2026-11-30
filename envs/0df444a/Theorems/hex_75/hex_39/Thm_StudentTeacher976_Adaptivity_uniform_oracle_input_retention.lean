-- Prove2me | Theorems.hex_75.hex_39.Thm_StudentTeacher976_Adaptivity_uniform_oracle_input_retention
-- name    : StudentTeacher976.Adaptivity.uniform_oracle_input_retention
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T12:20:41.739841+00:00
-- url     : https://prove2.me/theorems/75392c15-8b0b-55e1-94b1-78a5f9babec3
-- title:
--   Uniform oracle computation can retain its original input
-- statement:
--   For a hierarchy level $i$ and every uniform oracle function $F\in\mathrm{FP}^{\Sigma_i^p}$, retaining the input together with its computed output preserves the class:
--
--   $$x\longmapsto\langle x,F(x)\rangle\ \in\ \mathrm{FP}^{\Sigma_i^p}.$$
--
--   The pair uses the published self-delimiting tuple encoding. One fixed finite transition-table machine and polynomial clock work on every raw word, with one fixed oracle in $\Sigma_i^p$. This is the context-preservation operation needed when the student and the decision simulation keep their original input while computing candidates, replies or verification bits.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 (student receives original input and prior replies), Section3.1 p20 normalized witness batches and p21 Algorithm1 (input is retained during simulated games and witness verification). Operational input-context preservation used in these computations.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_oracle_input_retention (i : ℕ) (F : Word → Word) (hF : InFP i F) :
    InFP i (fun x => tup [x,F x]) := by sorry
