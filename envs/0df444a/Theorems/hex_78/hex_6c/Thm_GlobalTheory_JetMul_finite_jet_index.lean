-- Prove2me | Theorems.hex_78.hex_6c.Thm_GlobalTheory_JetMul_finite_jet_index
-- name    : GlobalTheory.JetMul.finite_jet_index
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:19:06.481755+00:00
-- url     : https://prove2.me/theorems/786c9516-77f2-57f1-9dd1-9616c0a9c539
-- title:
--   Jet Mul: finite jet index
-- statement:
--   The Jet Mul construction uses the finite jet index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetRingReprMulPowerSeries.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetRingReprMulPowerSeries.lean#L8-L17

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_82.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetRingReprMulPowerSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatJet
open scoped Classical
open GlobalTheory GlobalTheory.JetMul

theorem GlobalTheory.JetMul.finite_jet_index {I : Type} [Fintype I] {n : ℕ} : Finite (Idx I n) := by sorry
