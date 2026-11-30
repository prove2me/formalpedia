-- Prove2me | Theorems.hex_a3.hex_e2.Thm_GlobalTheory_T_isKummerTorsorSplitting_kummerTorsorSplitting
-- name    : GlobalTheory.T.isKummerTorsorSplitting_kummerTorsorSplitting
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T23:29:05.961133+00:00
-- url     : https://prove2.me/theorems/a3e251b4-3646-5d78-a3c7-063dcaf969de
-- title:
--   T: is Kummer Torsor Splitting kummer Torsor Splitting
-- statement:
--   The T construction uses the is Kummer Torsor Splitting kummer Torsor Splitting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsKummerTorsorSplittingKummerTorsorSplittingStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsKummerTorsorSplittingKummerTorsorSplittingStatement.lean#L7-L11

import Mathlib
import Definitions.hex_f1.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKummerTorsorSplittingKummerTorsorSplitting
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKummerTorsorSplittingKummerTorsorSplittingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isKummerTorsorSplitting_kummerTorsorSplitting : ∀ (q : ℕ) [NeZero q], IsKum q (kumT q) := by sorry
