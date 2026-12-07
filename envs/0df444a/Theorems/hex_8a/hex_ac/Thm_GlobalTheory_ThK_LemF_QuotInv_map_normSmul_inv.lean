-- Prove2me | Theorems.hex_8a.hex_ac.Thm_GlobalTheory_ThK_LemF_QuotInv_map_normSmul_inv
-- name    : GlobalTheory.ThK.LemF.QuotInv.map_normSmul_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:44:35.997429+00:00
-- url     : https://prove2.me/theorems/8aac50ff-41dc-5af7-8577-41c007f76817
-- title:
--   Quot Inv: map norm Smul inv
-- statement:
--   The Quot Inv construction uses the map norm Smul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarSkewScalingIdele.lean#L105-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarSkewScalingIdele.lean#L105-L135

import Mathlib
import Definitions.hex_5e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabAtPair
import Definitions.hex_1a.hex_2e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalUnitScalingHaarProductFormula
import Definitions.hex_08.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarSkewScalingIdele
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.QuotInv
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.LemF.QuotInv.map_normSmul_inv (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (h : IsCMExt F E σ) (hσ : ∀ e, σ (σ e) = e) (v : Pl F) (t : (AE F E)ˣ)
    (ht : t ∈ idelesAt E (evFin F v)) (ν : Measure (skewAt σ (evFin F v))) (hν : ν.IsAddHaarMeasure) :
    ν.map (normSmul hσ (t⁻¹ : (AE F E)ˣ).1) = absE F E t • ν := by sorry
