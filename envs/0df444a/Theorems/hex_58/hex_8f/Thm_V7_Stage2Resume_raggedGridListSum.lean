-- Prove2me | Theorems.hex_58.hex_8f.Thm_V7_Stage2Resume_raggedGridListSum
-- name    : V7.Stage2Resume.raggedGridListSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:40:44.050421+00:00
-- url     : https://prove2.me/theorems/588fa9cc-971f-5908-817f-50930bae6ed0
-- title:
--   Stage2 Resume: ragged Grid List Sum
-- statement:
--   The Stage2 Resume construction uses the ragged Grid List Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage2Resume/Transport.lean#L21-L31
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage2Resume/Transport.lean#L21-L31

import Definitions.hex_c1.hex_02.Def_V7_Proofs_Stage2Resume_Positivity
import Definitions.hex_28.hex_fd.Def_V7_Proofs_Stage2Resume_Transport
set_option autoImplicit true
open V7
open V7.Stage2Resume
open scoped BigOperators

theorem V7.Stage2Resume.raggedGridListSum (S : ℕ) (lastRadius : ℕ → ℕ)
    (f : ℕ → ℕ → ℝ) :
    (((List.range (S + 1)).flatMap (fun s =>
      (List.range (lastRadius s + 1)).map (fun j => f s j))).sum) =
      ∑ s ∈ Finset.range (S + 1),
        ∑ j ∈ Finset.range (lastRadius s + 1), f s j := by sorry
