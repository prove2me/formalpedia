-- Prove2me | Theorems.hex_d2.hex_65.Thm_StudentTeacher976_Adaptivity_uniform_selector_nonexistence_iff_unbounded_failure_lengths
-- name    : StudentTeacher976.Adaptivity.uniform_selector_nonexistence_iff_unbounded_failure_lengths
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T16:50:28.660364+00:00
-- url     : https://prove2.me/theorems/d265cc1a-8012-5fda-b39b-086258f004c6
-- title:
--   No uniform selector exactly when every candidate fails at unbounded lengths
-- statement:
--   Let $R$ be any total search relation and fix a hierarchy level $i$. Absence of a uniform level-$i$ selector is equivalent to failure of every uniform candidate function at arbitrarily large positive input lengths:
--
--   $$\begin{aligned}
--   &\neg\exists g\in\mathrm{FP}^{\Sigma_i^p}\;\forall x\;R(x,g(x))\\
--   &\quad\Longleftrightarrow\quad
--   \forall f\in\mathrm{FP}^{\Sigma_i^p}\;\forall N\;\exists x:\quad
--   0<|x|\ \land\ N\le|x|\ \land\ \neg R(x,f(x)).
--   \end{aligned}$$
--
--   No verification procedure or global valid-answer length bound is assumed for $R$. Totality allows any fixed finite set of failed inputs to be repaired with fixed machine constants. This characterizes the asymptotic content of uniform selector nonexistence and justifies disregarding finitely many small input lengths.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.1 p6 totality, Definition1.2 p7 uniform all-input students, AppendixA pp39–40 large-size conversion. Derived uniform search-hardness characterization using finite small-input replacement, retaining all hierarchy levels and arbitrarily large positive lengths.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_selector_nonexistence_iff_unbounded_failure_lengths (i : ℕ) (R : SearchRelation) (htotal : ∀ x,∃ y,R x y) :
    (¬ ∃ g : Word → Word,InFP i g ∧ ∀ x,R x (g x)) ↔
      ∀ f : Word → Word,InFP i f → ∀ N : ℕ,∃ x : Word,
        0<x.length ∧ N≤x.length ∧ ¬ R x (f x) := by sorry
