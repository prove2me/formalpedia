-- Prove2me | Theorems.hex_95.hex_27.Thm_GlobalTheory_LocTypeDiffs_mem_imgSpan
-- name    : GlobalTheory.LocTypeDiffs.mem_imgSpan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:35:20.421254+00:00
-- url     : https://prove2.me/theorems/95275e47-6870-5e10-b04a-1d32f6e5f07b
-- title:
--   Loc Type Diffs: mem img Span
-- statement:
--   The Loc Type Diffs construction uses the mem img Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedLocalRealPlaceScaling.lean#L29-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedLocalRealPlaceScaling.lean#L29-L55

import Mathlib
import Definitions.hex_74.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocType
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_ec.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFinitePureTensors
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_64.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaLatticeSum
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_00.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelCoinvariantStatement
import Definitions.hex_5c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelDecayStatement
import Definitions.hex_59.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodPlaceInducedIntertwinerExistsStatement
import Definitions.hex_3d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralLinearStatement
import Definitions.hex_fc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFactorizationAwayBaseStatement
import Definitions.hex_bf.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFactorizationBasePlaceStatement
import Definitions.hex_03.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantLocalFunctionalUniqueStatement
import Definitions.hex_46.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSchwartzStableUnderW
import Definitions.hex_60.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLocalRealPlaceScaling
import Theorems.hex_b2.hex_db.Thm_GlobalTheory_Core_Rk_MITower_ker
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_5c.hex_cd.Thm_GlobalTheory_NormSum_Pair_eqv
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.LocTypeGood
noncomputable section
open GlobalTheory GlobalTheory.LocTypeDiffs
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem GlobalTheory.LocTypeDiffs.mem_imgSpan {Γ V W A : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup A] [Module ℂ A] (π : Representation ℂ Γ V) (ρ : Representation ℂ Γ W) (S : Submodule ℂ A)
    (P : A →ₗ[ℂ] V) (L : A →ₗ[ℂ] W) (d : Γ) (onto : ∀ f, ∃ s ∈ S, P s = f) (ker : ∀ s ∈ S, P s = 0 → L s = 0)
    (eqv : ∀ g, ∀ s ∈ S, ∃ s₁ ∈ S, P s₁ = π (d⁻¹ * g * d) (P s) ∧ L s₁ = ρ g (L s)) :
    ∀ s ∈ S, L s ∈ imgSpan π ρ := by sorry
