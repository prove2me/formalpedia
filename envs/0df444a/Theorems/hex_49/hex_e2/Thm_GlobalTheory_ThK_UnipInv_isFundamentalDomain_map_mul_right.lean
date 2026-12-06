-- Prove2me | Theorems.hex_49.hex_e2.Thm_GlobalTheory_ThK_UnipInv_isFundamentalDomain_map_mul_right
-- name    : GlobalTheory.ThK.UnipInv.isFundamentalDomain_map_mul_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:04:54.347738+00:00
-- url     : https://prove2.me/theorems/49e2aab4-52c5-5966-aa1e-839128e8071e
-- title:
--   Unip Inv: is Fundamental Domain map mul right
-- statement:
--   The Unip Inv construction uses the is Fundamental Domain map mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermLeftUnipotentInvariant.lean#L26-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermLeftUnipotentInvariant.lean#L26-L39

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

theorem GlobalTheory.ThK.UnipInv.isFundamentalDomain_map_mul_right {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) (μ : Measure G) (𝓕 : Set G)
    (h : IsFundamentalDomain Γ 𝓕 μ) (g : G) :
    IsFundamentalDomain Γ ((· * g⁻¹) ⁻¹' 𝓕) (μ.map (· * g)) := by sorry
