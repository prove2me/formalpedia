-- Prove2me | Theorems.hex_b6.hex_a0.Thm_StudentTeacher976_Adaptivity_tuple_student_normalization_idempotent_all_batches
-- name    : StudentTeacher976.Adaptivity.tuple_student_normalization_idempotent_all_batches
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T16:11:55.401817+00:00
-- url     : https://prove2.me/theorems/b6a0ad76-1cfd-5f3a-bdac-17805da8ceab
-- title:
--   Tuple-student normalization is a projection on all candidate batches
-- statement:
--   Fix a witness presentation $W$, any tuple student $f$, any input tuple $X$, round $t$ and preceding reply history $H$. The operational normalizer chooses the first valid witness at each coordinate from preceding reply tuples and current guesses, retaining the original coordinate if none exists.
--
--   Normalization is idempotent on every batch:
--
--   $$\operatorname{Norm}_W(\operatorname{Norm}_W(f))(X,t,H)=\operatorname{Norm}_W(f)(X,t,H).$$
--
--   No row-length, history-shape, winning or hardness hypothesis is needed. In particular, candidate rows may have different lengths or extend beyond the input tuple. Missing coordinates use the definition's empty-word default. Exact witness widths ensure that if the empty word is valid at a coordinate, every valid witness at that coordinate is empty. This handles the default-coordinate cases and strengthens the shaped-batch projection property.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p20 normalized student convention; mission operational normalization and exact witness-length padding in Definitions1.1–1.2 pp6–7. Derived structural strengthening: the published normalization is idempotent even on unshaped candidate batches and arbitrary histories.

import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.tuple_student_normalization_idempotent_all_batches {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply)) :
    normalize W (normalize W f) X t H=normalize W f X t H := by sorry
