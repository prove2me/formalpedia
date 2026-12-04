-- Prove2me | Theorems.hex_53.hex_90.Thm_GlobalTheory_SliceTwoSmooth_eventually_chart_eq
-- name    : GlobalTheory.SliceTwoSmooth.eventually_chart_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:23:32.113456+00:00
-- url     : https://prove2.me/theorems/5390f1bb-efe2-538d-9125-cf7c0c72a509
-- title:
--   Slice Two Smooth: eventually chart eq
-- statement:
--   The Slice Two Smooth construction uses the eventually chart eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermSliceCuspForm.lean#L222-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermSliceCuspForm.lean#L222-L244

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_aa.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkGLOneCorner
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_57.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermSliceCuspForm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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

theorem GlobalTheory.SliceTwoSmooth.eventually_chart_eq (φ : Sm E a) (hlev : IsOpen {k | finRep E a k φ = φ}) (G : GA E a)
    (u₀ : BlockIx a r → Ad E) :
    ∀ᶠ u in 𝓝 u₀, ∀ y, chart φ.1 (unip u * G) y = chart φ.1 (unip u₀ * G)
      (toL (Matrix.of (toL (Matrix.GeneralLinearGroup.map (pInf E) ((unip u₀ * G)⁻¹ * (unip u * G))).val) *
        Matrix.of y)) := by sorry
