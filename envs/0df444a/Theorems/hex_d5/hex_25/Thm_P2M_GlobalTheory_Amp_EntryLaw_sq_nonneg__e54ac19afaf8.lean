-- Prove2me | Theorems.hex_d5.hex_25.Thm_P2M_GlobalTheory_Amp_EntryLaw_sq_nonneg__e54ac19afaf8
-- name    : P2M_GlobalTheory_Amp_EntryLaw_sq_nonneg__e54ac19afaf8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:31:11.872702+00:00
-- url     : https://prove2.me/theorems/d525b23b-984a-4cb6-b0e2-37a24e7bb805
-- title:
--   P2 M Global Theory Amp Entry Law sq nonneg  e54ac19afaf8: P2 M Global Theory Amp Entry Law sq nonneg  e54ac19afaf8
-- statement:
--   The P2 M Global Theory Amp Entry Law sq nonneg  e54ac19afaf8 construction uses the P2 M Global Theory Amp Entry Law sq nonneg  e54ac19afaf8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarUnitaryLastDiagonalEntryLaw.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarUnitaryLastDiagonalEntryLaw.lean#L16-L18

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

theorem P2M_GlobalTheory_Amp_EntryLaw_sq_nonneg__e54ac19afaf8 {n : ℕ} (x : Fin n → ℂ) : 0 ≤ _root_.GlobalTheory.Amp.EntryLaw.sq x := by sorry

alias «GlobalTheory».«Amp».«EntryLaw».«sq_nonneg'» := P2M_GlobalTheory_Amp_EntryLaw_sq_nonneg__e54ac19afaf8
