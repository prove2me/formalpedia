-- Prove2me | Theorems.hex_a2.hex_a3.Thm_StudentTeacher976_Adaptivity_uniform_advised_word_output_polynomial_bound
-- name    : StudentTeacher976.Adaptivity.uniform_advised_word_output_polynomial_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T08:59:05.784283+00:00
-- url     : https://prove2.me/theorems/a2a3687d-6199-5e92-a8f3-a38ac14d1291
-- title:
--   Uniform polynomial output bounds including inherited advice
-- statement:
--   Let $i\ge0$ and let $F$ be a total oracle string computation with polynomial advice. Thus one fixed polynomial-clock oracle machine computes $F(x)$ from $x$ and one advice word $a(|x|)$, with one polynomial bounding all advice lengths. Then there is one polynomial $B$ such that
--
--   $$\forall x\in\{0,1\}^*:\ |F(x)|\le B(|x|).$$
--
--   The bound includes the inherited advice supplied to the machine. Advice is length-uniform and need not be computable. This output estimate justifies polynomial sizes of intermediate words when the source's nonuniform student and decision procedures are composed or applied to batches.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 and Section3.1 pp20–22, polynomial-time student calls and polynomial advice in Algorithm1. Operational supporting estimate for the published length-uniform InFPAdvice model; time is measured on the full encoded input including advice.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.uniform_advised_word_output_polynomial_bound {i : ℕ} {F : Word → Word} (hF : InFPAdvice i F) :
    ∃ B : Polynomial ℕ, ∀ x, (F x).length ≤ B.eval x.length := by sorry
