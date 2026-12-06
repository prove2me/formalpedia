-- Prove2me | Theorems.hex_c2.hex_75.Thm_GlobalTheory_ThK_UnipInv_setIntegral_map_mul_right
-- name    : GlobalTheory.ThK.UnipInv.setIntegral_map_mul_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:07:17.068512+00:00
-- url     : https://prove2.me/theorems/c275024f-b44e-56e5-9886-5a5bb6a8b336
-- title:
--   Unip Inv: set Integral map mul right
-- statement:
--   The Unip Inv construction uses the set Integral map mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermLeftUnipotentInvariant.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermLeftUnipotentInvariant.lean#L41-L48

import Mathlib
import Definitions.hex_57.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilOne
import Definitions.hex_79.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermLeftUnipotentInvariant
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.RealLift.OneParam GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.RealK GlobalTheory.ThK.StepK
open MeasureTheory
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipInv

theorem GlobalTheory.ThK.UnipInv.setIntegral_map_mul_right {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) (𝓕 : Set G) (g : G) (φ : G → ℂ) :
    ∫ v in (· * g⁻¹) ⁻¹' 𝓕, φ v ∂(μ.map (· * g)) = ∫ x in 𝓕, φ (x * g) ∂μ := by sorry
