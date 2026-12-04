-- Prove2me | Theorems.hex_49.hex_b7.Thm_GlobalTheory_SliceTwoSmooth_chart_unip_add
-- name    : GlobalTheory.SliceTwoSmooth.chart_unip_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:32:30.011984+00:00
-- url     : https://prove2.me/theorems/49b71377-903a-5b54-b971-e0772c7d9183
-- title:
--   Slice Two Smooth: chart unip add
-- statement:
--   The Slice Two Smooth construction uses the chart unip add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermSliceCuspForm.lean#L202-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermSliceCuspForm.lean#L202-L212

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

theorem GlobalTheory.SliceTwoSmooth.chart_unip_add {φ : GA E a → ℂ} (hl : ∀ γ g, φ (ratGL E a γ * g) = φ g) (G : GA E a)
    {γ : BlockIx a r → Ad E} (hγ : γ ∈ ratN E a r) (u : BlockIx a r → Ad E) :
    chart φ (unip (γ + u) * G) = chart φ (unip u * G) := by sorry
