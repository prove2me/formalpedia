-- Prove2me | Theorems.hex_5a.hex_06.Thm_StudentTeacher976_Adaptivity_tuple_student_normalization_idempotent
-- name    : StudentTeacher976.Adaptivity.tuple_student_normalization_idempotent
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T16:07:19.876142+00:00
-- url     : https://prove2.me/theorems/5a064ef6-2763-52b2-bfb5-7a7476dcbbb5
-- title:
--   Normalizing a shaped tuple-student batch twice has the same result
-- statement:
--   Fix a witness presentation $W$, a tuple student $f$, an input tuple $X$, a round $t$ and a preceding reply history $H$. Suppose every row in the current candidate batch has exactly $|X|$ coordinates. Normalize a batch by replacing each coordinate with the first valid witness available in the preceding reply tuples and current candidate rows, retaining the original coordinate if none exists.
--
--   Applying this normalization a second time leaves the batch unchanged:
--
--   $$\operatorname{Norm}_W(\operatorname{Norm}_W(f))(X,t,H)=\operatorname{Norm}_W(f)(X,t,H).$$
--
--   No winning, history-shape or language-hardness premise is required. The equality preserves the ordered list of rows and their actual witness values. It expresses normalization as a projection onto the batches already normalized for this fixed input and history, as used when assuming a normalized student in Section3.1.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p20 normalized student assumption and sharing all witnesses already derived from the teacher. Derived idempotence property of the published operational first-valid normalization, with the source tuple-row shape retained.

import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.tuple_student_normalization_idempotent {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply))
    (hshape : ∀ Y∈f X t H,Y.length=X.length) :
    normalize W (normalize W f) X t H=normalize W f X t H := by sorry
