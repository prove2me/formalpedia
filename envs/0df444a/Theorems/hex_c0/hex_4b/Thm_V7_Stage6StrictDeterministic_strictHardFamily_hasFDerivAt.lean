-- Prove2me | Theorems.hex_c0.hex_4b.Thm_V7_Stage6StrictDeterministic_strictHardFamily_hasFDerivAt
-- name    : V7.Stage6StrictDeterministic.strictHardFamily_hasFDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:33:39.924429+00:00
-- url     : https://prove2.me/theorems/c04ba547-d300-41d6-bdff-4b157deb9a0e
-- title:
--   Stage6 Strict Deterministic: strict Hard Family has FDeriv At
-- statement:
--   The Stage6 Strict Deterministic construction uses the strict Hard Family has FDeriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/HardInstance.lean#L37-L53
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/HardInstance.lean#L37-L53

import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Definitions.hex_bd.hex_c4.Def_V7_Proofs_Stage6StrictDeterministic_HardInstance
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic

theorem V7.Stage6StrictDeterministic.strictHardFamily_hasFDerivAt {eps H : ℝ} (x0 : StrictPoint)
    (hH : 0 < H) (x : StrictPoint) :
    HasFDerivAt (strictHardFamily eps x0 H)
      (scalarPairingCLM (hardSlope eps H (x 0 - x0 0))) x := by sorry
