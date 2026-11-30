-- Prove2me | Theorems.hex_c4.hex_04.Thm_StudentTeacher976_Adaptivity_delta_uniform_list_quantification
-- name    : StudentTeacher976.Adaptivity.delta_uniform_list_quantification
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T12:49:22.444458+00:00
-- url     : https://prove2.me/theorems/c404311b-ff95-58aa-927c-995604a818c1
-- title:
--   Deterministic oracle languages admit uniform finite-list quantification
-- statement:
--   Fix $i\ge0$ and a deterministic oracle language $L\in\Delta_{i+1}^p$. Let $A(x)$ be a finite list of words such that the encoded-list function $x\mapsto\langle A(x)\rangle$ belongs to $\mathrm{FP}^{\Sigma_i^p}$. Then both languages
--
--   $$\{x:\exists w\in A(x),\ w\in L\},\qquad\{x:\forall w\in A(x),\ w\in L\}$$
--
--   belong to $\Delta_{i+1}^p$. Existential membership is false and universal membership true for an empty generated list. Every resulting language has an actual globally clocked fixed-oracle decider on all raw input words. The computability hypothesis charges the complete generated list, so it does not allow an exponentially large enumeration without a polynomial output bound. This is the finite supplied-query quantification used in coordinate checking and the advice algorithm.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p19 finite coordinate verifier, p20 checking supplied parallel candidate witnesses, p21 Algorithm1 lines2–4 accepting when a supplied simulation succeeds. Operational deterministic closure under existential and universal quantification over a uniformly generated finite list.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.delta_uniform_list_quantification (i : ℕ) (L : Language) (hL : L∈Delta i)
    (A : Word → List Word) (hA : InFP i (fun x => tup (A x))) :
    {x | ∃ w∈A x,w∈L}∈Delta i ∧
    {x | ∀ w∈A x,w∈L}∈Delta i := by sorry
