-- Prove2me | Theorems.hex_4e.hex_a6.Thm_StudentTeacher976_Adaptivity_delta_uniform_guarded_preimage
-- name    : StudentTeacher976.Adaptivity.delta_uniform_guarded_preimage
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T11:46:31.973175+00:00
-- url     : https://prove2.me/theorems/4ea69e21-050d-523f-89fa-00c57a5aafcf
-- title:
--   Uniform guarded input transformations preserve the deterministic oracle class
-- statement:
--   Fix a hierarchy level $i$, a language $L\in\Delta_{i+1}^p$, a uniform oracle word function $F\in\mathrm{FP}^{\Sigma_i^p}$, and a pure polynomial-time Boolean guard $C$. Then
--
--   $$\{x:C(x)=\mathrm{true}\ \land\ F(x)\in L\}\in\Delta_{i+1}^p.$$
--
--   The resulting decision program has one fixed hierarchy oracle and one global polynomial clock on every input word. In particular, a pure exact-encoding check may guard a uniform input projection, rejecting malformed structured encodings without assuming they were valid before the computation.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section1.2.1 pp6–7 Delta oracle verifier conventions and Definition1.1 p6 refutable predicates; Section3.1 p19 auxiliary verifier. Supporting class closure for exact self-delimiting verifier interfaces, including malformed inputs under the mission all-word machine convention.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Definitions.hex_9d.hex_ff.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Basic
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity Turing.MultiTapeTM

theorem StudentTeacher976.Adaptivity.delta_uniform_guarded_preimage (i : ℕ) (L : Language) (hL : L∈Delta i)
    (F : Word → Word) (hF : InFP i F) (C : Word → Bool)
    (hC : ComputableTidilyInPolyTime C encBits encBool) :
    {x | C x=true ∧ F x∈L}∈Delta i := by sorry
