-- Prove2me | Theorems.hex_bd.hex_28.Thm_GlobalTheory_KFixedVanish_exists_fixed
-- name    : GlobalTheory.KFixedVanish.exists_fixed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T09:34:19.275686+00:00
-- url     : https://prove2.me/theorems/bd28c6d8-3188-50e3-b590-6cedda0c0629
-- title:
--   KFixed Vanish: exists fixed
-- statement:
--   The KFixed Vanish construction uses the exists fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedModelThetaRestriction.lean#L27-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedModelThetaRestriction.lean#L27-L83

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_7c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstMemberMaximalCompactPreservesPolynomialFock
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_4b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneLeftInverseExists
import Definitions.hex_cd.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementSkewHermitian
import Definitions.hex_ba.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementSignature
import Definitions.hex_df.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementLattice
import Definitions.hex_3e.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementDualLattice
import Definitions.hex_7e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementCartan
import Definitions.hex_ad.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementSplitBasis
import Definitions.hex_f6.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaPairPolynomialCompactStatement
import Definitions.hex_42.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionPreservesLintegralStatement
import Definitions.hex_1f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedModelThetaRestriction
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
open GlobalTheory GlobalTheory.KFixedVanish
open scoped Classical

theorem GlobalTheory.KFixedVanish.exists_fixed {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
    (μ : Measure (κ → mixedEmbedding.mixedSpace F)) [μ.IsAddHaarMeasure]
    (U V : Submodule ℂ (SInf F κ)) (hV : FiniteDimensional ℂ V) (hUV : U ≤ V)
    (T : Set (SInf F κ →ₗ[ℂ] SInf F κ)) (hT : ∀ A ∈ T, ∀ v ∈ V, A v - v ∈ U)
    (hiso : ∀ A ∈ T, ∀ v : SInf F κ, ∫⁻ x, ‖A v x‖ₑ ^ 2 ∂μ = ∫⁻ x, ‖v x‖ₑ ^ 2 ∂μ) :
    ∀ f ∈ V, ∃ u ∈ U, ∀ A ∈ T, A (f - u) = f - u := by sorry
