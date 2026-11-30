-- Prove2me | Theorems.hex_ca.hex_ca.Thm_StudentTeacher976_Adaptivity_delta_poly_advised_list_quantification
-- name    : StudentTeacher976.Adaptivity.delta_poly_advised_list_quantification
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T12:51:29.667393+00:00
-- url     : https://prove2.me/theorems/cacaf7e1-6fc8-5c83-b619-201cd6b184f9
-- title:
--   Advised deterministic oracle languages admit finite-list quantification
-- statement:
--   Fix $i\ge0$ and $L\in\Delta_{i+1}^p/\mathrm{poly}$. Let $A(x)$ be a finite list of words such that $x\mapsto\langle A(x)\rangle$ lies in $\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$. Then
--
--   $$\{x:\exists w\in A(x),w\in L\},\qquad\{x:\forall w\in A(x),w\in L\}$$
--
--   both belong to $\Delta_{i+1}^p/\mathrm{poly}$. Each resulting decider has one fixed oracle program, a global polynomial clock and polynomial advice depending only on the original input length. List entries may have different lengths. Empty generated lists give false existential membership and true universal membership. The complete encoded list is charged by the generator's computation, so no unbounded cross-input enumeration is implicit. This formalizes finite advised verification in the source simulation procedure.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp20–21 supplied coordinate checks and Algorithm1 lines2–4 testing advised simulation outputs; Theorem1.4 p7 polynomial-advice decision class. Operational finite existential and universal membership over a completely generated advised list.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.delta_poly_advised_list_quantification (i : ℕ) (L : Language) (hL : L∈DeltaPoly i)
    (A : Word → List Word) (hA : InFPAdvice i (fun x => tup (A x))) :
    {x | ∃ w∈A x,w∈L}∈DeltaPoly i ∧
    {x | ∀ w∈A x,w∈L}∈DeltaPoly i := by sorry
