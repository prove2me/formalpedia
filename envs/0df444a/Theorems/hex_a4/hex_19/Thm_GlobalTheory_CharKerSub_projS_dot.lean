-- Prove2me | Theorems.hex_a4.hex_19.Thm_GlobalTheory_CharKerSub_projS_dot
-- name    : GlobalTheory.CharKerSub.projS_dot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:35:56.495533+00:00
-- url     : https://prove2.me/theorems/a4198ef7-6d2f-58ca-804d-be46197c6af4
-- title:
--   Char Ker Sub: proj S dot
-- statement:
--   The Char Ker Sub construction uses the proj S dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicFunctionalVanishing.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicFunctionalVanishing.lean#L28-L32

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModels
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariant
import Definitions.hex_09.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterInvariantAdelicFormEqMulEvalZero
import Definitions.hex_f7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantFunctionalRestrict
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzLeviInverseTranspose
import Definitions.hex_fc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactOpenSeparating
import Definitions.hex_a2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceFormMapSurjective
import Definitions.hex_1f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOpenSchwartzFiniteDecompositionStatement
import Definitions.hex_fe.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubspaceAdaptedBasisChangeExistsStatement
import Definitions.hex_18.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFunctionalVanishing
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
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.CharKerSub

theorem GlobalTheory.CharKerSub.projS_dot {R : Type} [CommRing R] {κ : Type} [Fintype κ] (s : Set κ) (z y : κ → R) :
    projS s z ⬝ᵥ y = z ⬝ᵥ projS s y := by sorry
