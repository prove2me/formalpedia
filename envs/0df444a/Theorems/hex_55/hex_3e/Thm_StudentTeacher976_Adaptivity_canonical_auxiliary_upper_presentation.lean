-- Prove2me | Theorems.hex_55.hex_3e.Thm_StudentTeacher976_Adaptivity_canonical_auxiliary_upper_presentation
-- name    : StudentTeacher976.Adaptivity.canonical_auxiliary_upper_presentation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:58:17.81613+00:00
-- url     : https://prove2.me/theorems/553e56a2-5036-5b5e-8e6f-a8531b13c09d
-- title:
--   The retaining upper student has an explicit canonical presentation
-- statement:
--   Let $W$ be a polynomially bounded witness presentation of a language $L$ at hierarchy level $i$, and let $r$ satisfy the source's round-function assumptions. The raw witness-tuple relation associated with $W$ and $r$ has a faithful presentation $P$ with the following properties:
--
--   1. Its test is exactly the canonical coordinate-and-witness test.
--   2. Its refutation length on a raw input $x$ is exactly $|x|+b_W(|x|)$, where $b_W$ is the witness-length polynomial.
--   3. The published student that retains valid witnesses from earlier replies is uniform, has polynomially bounded candidates and rejects beyond the round budget.
--   4. This same student wins against every legal teacher-reply history in the resource budget
--
--   $$
--   (r(|x|)+1,\ 1).
--   $$
--
--   The statement covers all raw words, including malformed block inputs and the empty input, with the mission's resource conventions. No language-hardness assumption or lower-budget query function is used.
--
--   This exposes the canonical presentation behind the source's upper-bound construction on p19. Retaining its precise test and refutation width is useful when the upper and lower arguments must operate on one common presentation.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 p19, definition of the witness-tuple relation and the r(m)+1 single-query upper student; Definitions1.1–1.2 pp6–7 and mission raw-length/padding conventions.

import Definitions.hex_d5.hex_d6.Def_StudentTeacher976_Adaptivity_Auxiliary
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.canonical_auxiliary_upper_presentation (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r : ℕ → ℕ) (hr : AdmissibleRounds r) :
    ∃ P : RefutablePresentation i (auxiliaryRelation W r),
      (∀ x y z, P.test x y z ↔ auxiliaryTest W r x y z) ∧
      P.refutationLength=Polynomial.X+W.length ∧
      UniformStudent i (auxiliaryStudent W r) ∧
      StudentShape P (fun m => r m+1) (fun _ => 1) (auxiliaryStudent W r) ∧
      StudentWins P (fun m => r m+1) (fun _ => 1) (auxiliaryStudent W r) := by sorry
