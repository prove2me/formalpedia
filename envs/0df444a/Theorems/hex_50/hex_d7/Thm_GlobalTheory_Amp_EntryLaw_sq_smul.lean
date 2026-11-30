-- Prove2me | Theorems.hex_50.hex_d7.Thm_GlobalTheory_Amp_EntryLaw_sq_smul
-- name    : GlobalTheory.Amp.EntryLaw.sq_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:10:19.057056+00:00
-- url     : https://prove2.me/theorems/50d731b5-45d9-52a0-b59b-afb3b89de98c
-- title:
--   Entry Law: sq smul
-- statement:
--   The Entry Law construction uses the sq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarUnitaryLastDiagonalEntryLaw.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarUnitaryLastDiagonalEntryLaw.lean#L24-L28

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_5c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryMulVecEqOfFormEq
import Definitions.hex_52.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarUnitaryLastDiagonalEntryLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.EntryLaw

theorem GlobalTheory.Amp.EntryLaw.sq_smul {n : ℕ} (c : ℝ) (x : Fin n → ℂ) : sq (c • x) = c ^ 2 * sq x := by sorry
