-- Prove2me | Theorems.hex_4d.hex_57.Thm_GlobalTheory_XTermFinParts_exists_compact_annihilator
-- name    : GlobalTheory.XTermFinParts.exists_compact_annihilator
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:49:54.421465+00:00
-- url     : https://prove2.me/theorems/4d57e414-6ba8-569e-a12a-c24905673555
-- title:
--   XTerm Fin Parts: exists compact annihilator
-- statement:
--   The XTerm Fin Parts construction uses the exists compact annihilator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAStabilizerThetaFinite.lean#L153-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAStabilizerThetaFinite.lean#L153-L172

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_fb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPrimeAdditiveCharacterUnramified
import Definitions.hex_2d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosNatMemOpenAdeleSubgroup
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_af.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanCommutingIsometriesBounded
import Definitions.hex_15.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedNormCompactPreimage
import Definitions.hex_eb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionStableBaseChange
import Definitions.hex_09.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaFinite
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
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.XTermFinParts
variable {F : Type} [Field F] [NumberField F]
variable {ψ : AddChar (AF F) ℂ}

theorem GlobalTheory.XTermFinParts.exists_compact_annihilator (hψ : IsStd ψ) {N : Set (Af F)} (hN : N ∈ 𝓝 (0 : Af F)) :
    ∃ C : Set (Af F), IsCompact C ∧ ∀ y, (∀ a ∈ N, ψ (pairA F 0 (y * a)) = 1) → y ∈ C := by sorry
