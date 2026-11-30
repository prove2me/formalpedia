-- Prove2me | Theorems.hex_50.hex_28.Thm_P2M_GlobalTheory_ThetaPar_sm_mul__6ce3f4d6b6b2
-- name    : P2M_GlobalTheory_ThetaPar_sm_mul__6ce3f4d6b6b2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:14:40.86972+00:00
-- url     : https://prove2.me/theorems/50284d98-52b1-59e6-8e4a-2e689eaa47c9
-- title:
--   P2 M Global Theory Theta Par sm mul  6ce3f4d6b6b2: P2 M Global Theory Theta Par sm mul  6ce3f4d6b6b2
-- statement:
--   The P2 M Global Theory Theta Par sm mul  6ce3f4d6b6b2 construction uses the P2 M Global Theory Theta Par sm mul  6ce3f4d6b6b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormNatCastLe.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormNatCastLe.lean#L38-L39

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_ba.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaPar
variable {p : ℕ} [Fact p.Prime]

theorem P2M_GlobalTheory_ThetaPar_sm_mul__6ce3f4d6b6b2 {a b : ℂ_[p]} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ < 1 := by sorry

alias «GlobalTheory».«ThetaPar».«sm_mul'» := P2M_GlobalTheory_ThetaPar_sm_mul__6ce3f4d6b6b2
