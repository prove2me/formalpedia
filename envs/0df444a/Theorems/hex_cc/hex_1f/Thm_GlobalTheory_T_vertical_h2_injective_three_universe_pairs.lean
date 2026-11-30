-- Prove2me | Theorems.hex_cc.hex_1f.Thm_GlobalTheory_T_vertical_h2_injective_three_universe_pairs
-- name    : GlobalTheory.T.vertical_h2_injective_three_universe_pairs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:53:05.916815+00:00
-- url     : https://prove2.me/theorems/cc1f6e99-4f2e-5460-97a4-79bd698a4f7f
-- title:
--   T: vertical h2 injective three universe pairs
-- statement:
--   The T construction uses the vertical h2 injective three universe pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalH2InjectiveAllUniversesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalH2InjectiveAllUniversesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_eb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH2InjectiveAllUniverses
import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_ac.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH2InjectiveAllUniversesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.vertical_h2_injective_three_universe_pairs : VertHas.{1,1} (fun m ↦ Function.Injective m.h2) ∧ VertHas.{1,0} (fun m ↦ Function.Injective m.h2) ∧ VertHas.{0,0} (fun m ↦ Function.Injective m.h2) := by sorry
