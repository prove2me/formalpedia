-- Prove2me | Theorems.hex_89.hex_af.Thm_GlobalTheory_ThK_LiftContDef_continuous_setIntegral_cocompact
-- name    : GlobalTheory.ThK.LiftContDef.continuous_setIntegral_cocompact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:44:55.206992+00:00
-- url     : https://prove2.me/theorems/89af720b-933b-58df-a97b-1f77e34108d8
-- title:
--   Lift Cont Def: continuous set Integral cocompact
-- statement:
--   The Lift Cont Def construction uses the continuous set Integral cocompact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnisotropicUnitaryIntegralConverges.lean#L19-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnisotropicUnitaryIntegralConverges.lean#L19-L58

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_7b.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DblOpOfConst
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_cf.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualThetaConvergenceAnisotropic
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_68.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicUnitaryIntegralConverges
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LiftContDef

theorem GlobalTheory.ThK.LiftContDef.continuous_setIntegral_cocompact {Gr P : Type} [Group Gr] [TopologicalSpace Gr] [IsTopologicalGroup Gr]
    [MeasurableSpace Gr] [BorelSpace Gr] [TopologicalSpace P] (Γ : Subgroup Gr) [Countable Γ] (μ : Measure Gr)
    [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] (𝓕 C : Set Gr) (h𝓕 : IsFundamentalDomain Γ 𝓕 μ)
    (hC : IsCompact C) (hcov : ∀ h : Gr, ∃ γ ∈ Γ, ∃ c ∈ C, h = γ * c) (K : Gr → P → ℂ)
    (hK : Continuous fun z : Gr × P => K z.1 z.2) (hinv : ∀ γ ∈ Γ, ∀ g p, K (γ * g) p = K g p) :
    Continuous fun p => ∫ g in 𝓕, K g p ∂μ := by sorry
