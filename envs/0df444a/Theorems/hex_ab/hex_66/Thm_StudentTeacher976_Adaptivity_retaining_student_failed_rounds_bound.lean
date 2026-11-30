-- Prove2me | Theorems.hex_ab.hex_66.Thm_StudentTeacher976_Adaptivity_retaining_student_failed_rounds_bound
-- name    : StudentTeacher976.Adaptivity.retaining_student_failed_rounds_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:03:44.047172+00:00
-- url     : https://prove2.me/theorems/ab66d646-3a10-5754-be1c-25c95b1c32a1
-- title:
--   Distinct positive input words bound retaining-student failures
-- statement:
--   This sharpens the witness-retention count in the upper-game construction of §3.1.
--
--   Let $W$ present the positive witnesses for a language $L$, and let a raw input $x$ decode to a tuple $X$ under its round function. Consider a prefix of $h$ single-query reply batches, all of one fixed reply width. At each stage use the actual canonical retaining candidate, formed from the preceding batches. Suppose every stage in the prefix fails the canonical coordinate-and-witness test. Then
--
--   $$
--   h\le \bigl|\{a\in\operatorname{set}(X):a\in L\}\bigr|.
--   $$
--
--   Repeated copies of the same input word are counted only once. No computational bound, language hardness or admissibility assumption on the round function is needed for this finite progress assertion. The only run hypotheses are the actual candidate definition, valid raw-block decoding, legal batch shape and failure of every indicated test.
--
--   This is useful when the source's coordinate count is conservative because the tuple contains duplicates. It bounds unsuccessful interactions directly by the distinct positive inputs.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 p19, upper-game witness-retention argument. Strengthening of its at-most-p(n)-failed-rounds count to distinct positive input words, using the published retaining candidate.

import Definitions.hex_d5.hex_d6.Def_StudentTeacher976_Adaptivity_Auxiliary
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.retaining_student_failed_rounds_bound (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r : ℕ → ℕ) (x : Word) (X : List Word) (hx : blockInput r x=some X)
    (h w : ℕ) (H : List (List Word)) (hH : HistoryShape h 1 w H)
    (hfail : ∀ t : ℕ, t<h →
      ¬ auxiliaryTest W r x (tup (auxiliaryCandidate W x X (H.take t)))
        ((H.getD t []).getD 0 [])) :
    h ≤ (X.toFinset.filter fun a => a ∈ L).card := by sorry
