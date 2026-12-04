-- Prove2me | Theorems.hex_97.hex_17.Thm_GlobalTheory_SliceTwoSmooth_contDiff_blkMat_entry
-- name    : GlobalTheory.SliceTwoSmooth.contDiff_blkMat_entry
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:39:19.674191+00:00
-- url     : https://prove2.me/theorems/971775c6-93ea-5622-9acf-701d8ff23df8
-- title:
--   Slice Two Smooth: cont Diff blk Mat entry
-- statement:
--   The Slice Two Smooth construction uses the cont Diff blk Mat entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermSliceCuspForm.lean#L153-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermSliceCuspForm.lean#L153-L161

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_aa.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkGLOneCorner
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_57.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermSliceCuspForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
noncomputable section
open GlobalTheory GlobalTheory.SliceTwoSmooth
open Topology Filter
open scoped ContDiff
open GlobalTheory.LeviGA GlobalTheory.SliceTwo
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}
omit [IsTotallyComplex E]

theorem GlobalTheory.SliceTwoSmooth.contDiff_blkMat_entry (hr : r ≤ a) (i k : Fin a) :
    ContDiff ℝ ∞ (fun x : Lie E (a - r) => blkMat (Cinf E) hr (1, Matrix.of x) i k) := by sorry
