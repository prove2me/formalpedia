-- Prove2me | Theorems.hex_5f.hex_36.Thm_StudentTeacher976_Adaptivity_uniform_choice_from_supplied_witness_pool
-- name    : StudentTeacher976.Adaptivity.uniform_choice_from_supplied_witness_pool
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T13:55:30.78609+00:00
-- url     : https://prove2.me/theorems/5f36494f-ef20-5d5b-879b-ff47f840f253
-- title:
--   Uniform first-valid selection from a supplied witness pool
-- statement:
--   Fix a hierarchy level $i$, a language $L$, and an exact-length witness presentation $W$ whose verifier belongs to $\Delta_{i+1}^p$. There is one uniform function $G\in\mathrm{FP}^{\Sigma_i^p}$ such that, for every word $a$, finite supplied list $Z$ of candidate witnesses, and fallback word $d$,
--
--   $$G(\langle a,\langle Z\rangle,d\rangle)=\begin{cases}\text{the first valid witness for }a\text{ in }Z,&\text{if one exists},\d,&\text{otherwise}.\end{cases}$$
--
--   Validity includes the presentation's exact polynomial witness length. The list may be empty or contain malformed candidates, and the fallback is unrestricted. This implements the paper's preservation of known witnesses and its same-level verification of supplied candidates. It does not construct the supplied list or assert that a valid witness occurs in it.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p19 upper student retaining known witnesses with zero fillers, p20 normalization preserving all witnesses obtained from the teacher. First-valid supplied-pool implementation of these operations.

import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_choice_from_supplied_witness_pool (i : ℕ) (L : Language) (W : WitnessPresentation i L) :
    ∃ G : Word → Word, InFP i G ∧ ∀ (a : Word) (Z : List Word) (d : Word),
      G (tup [a,tup Z,d]) =
        (Z.find? fun w => @decide (ValidWitness W a w) (Classical.propDecidable _)).getD d := by sorry
