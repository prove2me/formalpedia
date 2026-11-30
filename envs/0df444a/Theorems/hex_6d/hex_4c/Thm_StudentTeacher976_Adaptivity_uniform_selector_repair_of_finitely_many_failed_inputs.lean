-- Prove2me | Theorems.hex_6d.hex_4c.Thm_StudentTeacher976_Adaptivity_uniform_selector_repair_of_finitely_many_failed_inputs
-- name    : StudentTeacher976.Adaptivity.uniform_selector_repair_of_finitely_many_failed_inputs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T16:44:44.942876+00:00
-- url     : https://prove2.me/theorems/6d4c04ab-6295-5b19-af87-c65dc372f57f
-- title:
--   Finitely many failed search inputs can be repaired uniformly
-- statement:
--   Let $R$ be a total search relation and let $f$ be a word function in $\mathrm{FP}^{\Sigma_i^p}$. Suppose $f$ is a valid selector outside a fixed finite set $S$:
--
--   $$\forall x\notin S,\quad R(x,f(x)).$$
--
--   Then $R$ has a globally correct uniform selector at the same level:
--
--   $$\exists g\in\mathrm{FP}^{\Sigma_i^p}\quad\forall x,\quad R(x,g(x)).$$
--
--   Totality supplies a valid answer on each exceptional input. Only the finitely many required answers are stored as constants in the repaired machine. No advice family, relation-verification procedure or global answer bound is needed for this finite-exception statement. The exceptional set and its chosen answers are fixed before all inputs.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.1 p6 totality and AppendixA pp39–40 large-size conversion. Derived uniform finite-exception selector repair used to supply valid answers on every fixed small input in the all-input resource-embedding construction.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_selector_repair_of_finitely_many_failed_inputs (i : ℕ) (R : SearchRelation) (htotal : ∀ x,∃ y,R x y)
    (f : Word → Word) (hf : InFP i f) (S : Finset Word)
    (hcorrect : ∀ x,x∉S → R x (f x)) :
    ∃ g : Word → Word,InFP i g ∧ ∀ x,R x (g x) := by sorry
