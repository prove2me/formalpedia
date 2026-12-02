-- Prove2me | Theorems.hex_9a.hex_db.Thm_GlobalTheory_T_tateTwist_finitary
-- name    : GlobalTheory.T.tateTwist_finitary
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T12:07:18.766022+00:00
-- url     : https://prove2.me/theorems/9adb39b0-3b20-5fc3-957c-24d09d57fe51
-- title:
--   T: tate Twist finitary
-- statement:
--   The T construction uses the tate Twist finitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistFinitaryStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistFinitaryStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a5.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistFinitary
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_08.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistFinitaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tateTwist_finitary : ∀ (q : ℕ) (i : ℤ), Finitary (tw q i) := by sorry
