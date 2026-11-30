-- Prove2me | Theorems.hex_6e.hex_d8.Thm_V7_Stage2Resume_raggedVisitGridSum
-- name    : V7.Stage2Resume.raggedVisitGridSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:12:09.21446+00:00
-- url     : https://prove2.me/theorems/6ed8362a-5ef2-55d0-94ee-a19200e6e526
-- title:
--   Stage2 Resume: ragged Visit Grid Sum
-- statement:
--   The Stage2 Resume construction uses the ragged Visit Grid Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage2Resume/Transport.lean#L33-L51
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage2Resume/Transport.lean#L33-L51

import Definitions.hex_c1.hex_02.Def_V7_Proofs_Stage2Resume_Positivity
import Definitions.hex_28.hex_fd.Def_V7_Proofs_Stage2Resume_Transport
set_option autoImplicit true
open V7
open V7.Stage2Resume
open scoped BigOperators

theorem V7.Stage2Resume.raggedVisitGridSum (eps Ma G a : ℝ) (S : ℕ)
    (lastRadius : ℕ → ℕ) :
    (((List.range (S + 1)).flatMap (fun s =>
      (List.range (lastRadius s + 1)).map (fun j =>
        { M := (2 : ℝ) ^ s * Ma,
          D := (2 : ℝ) ^ j * G / ((2 : ℝ) ^ s * Ma) : ControllerVisit }))).map
        (fun visit => (visit.M * visit.D / eps) ^ a)).sum =
      ∑ s ∈ Finset.range (S + 1),
        ∑ j ∈ Finset.range (lastRadius s + 1),
          ((((2 : ℝ) ^ s * Ma) *
            ((2 : ℝ) ^ j * G / ((2 : ℝ) ^ s * Ma)) / eps) ^ a) := by sorry
