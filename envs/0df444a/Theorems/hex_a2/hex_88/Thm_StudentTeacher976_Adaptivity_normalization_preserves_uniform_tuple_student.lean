-- Prove2me | Theorems.hex_a2.hex_88.Thm_StudentTeacher976_Adaptivity_normalization_preserves_uniform_tuple_student
-- name    : StudentTeacher976.Adaptivity.normalization_preserves_uniform_tuple_student
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T13:59:14.279074+00:00
-- url     : https://prove2.me/theorems/a2882185-576c-574d-8c8d-b0b62c8adada
-- title:
--   Normalization preserves a uniform tuple student at the same oracle level
-- statement:
--   Fix a hierarchy level $i$, a language $L$, an exact-length witness presentation $W$ with verifier in $\Delta_{i+1}^p$, and a tuple student $f$ realized by one uniform function in $\mathrm{FP}^{\Sigma_i^p}$. Let $N_W f$ be the source normalization: for each coordinate, use the first valid witness among the preceding reply tuples and the current simultaneous guesses, retaining the original candidate coordinate if no valid witness is available. Then
--
--   $$\operatorname{UniformTupleStudent}_i(f)\ \Longrightarrow\ \operatorname{UniformTupleStudent}_i(N_Wf).$$
--
--   One normalized realizer works for every encoded input tuple, round, and reply history, including malformed shapes and empty candidate batches. No advice is introduced. No winning, teacher, positivity, hardness, or bound on the number of replies is assumed. This supplies the same-level uniform computation required by the normalized-student step in the adaptivity proof.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p20 first paragraph: the student can be normalized to output witnesses already derived by the teacher; following paragraph on combining valid information among simultaneous guesses. Exact published normalization with original-coordinate fallback.

import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.normalization_preserves_uniform_tuple_student (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (f : TupleStudent) (hf : UniformTupleStudent i f) : UniformTupleStudent i (normalize W f) := by sorry
