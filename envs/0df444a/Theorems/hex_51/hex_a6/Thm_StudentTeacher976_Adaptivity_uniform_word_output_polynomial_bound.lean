-- Prove2me | Theorems.hex_51.hex_a6.Thm_StudentTeacher976_Adaptivity_uniform_word_output_polynomial_bound
-- name    : StudentTeacher976.Adaptivity.uniform_word_output_polynomial_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T08:43:16.181152+00:00
-- url     : https://prove2.me/theorems/51a6b36b-2545-5b8c-a69d-6a44ec7fd4fb
-- title:
--   Uniform polynomial output bounds from actual oracle-machine clocks
-- statement:
--   Let $i\ge0$ and let $F$ be a total string function computed by one polynomial-clock oracle machine with a fixed oracle in $\Sigma_i^p$. Then there is one polynomial $B$ such that
--
--   $$\forall x\in\{0,1\}^*:\ |F(x)|\le B(|x|).$$
--
--   The bound is uniform over all strings, including malformed encodings. It follows from the actual finite machine transitions and clock. This supplies polynomial candidate-length bounds for uniform students and polynomial length bounds for initial default answers in two-round game constructions.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions1.1–1.2 pp6–7 and Section3.1 p20, polynomially bounded outputs of uniform FP oracle students. Operational supporting lemma for the published QAdvFew.PoQOracle.OTM finite-transition machine and the mission InFP definition: output length is bounded by input length plus elapsed steps plus one.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_word_output_polynomial_bound {i : ℕ} {F : Word → Word} (hF : InFP i F) :
    ∃ B : Polynomial ℕ, ∀ x, (F x).length ≤ B.eval x.length := by sorry
