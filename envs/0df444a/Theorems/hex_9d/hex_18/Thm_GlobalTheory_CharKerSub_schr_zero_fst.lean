-- Prove2me | Theorems.hex_9d.hex_18.Thm_GlobalTheory_CharKerSub_schr_zero_fst
-- name    : GlobalTheory.CharKerSub.schr_zero_fst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:39:07.246519+00:00
-- url     : https://prove2.me/theorems/9d186b1a-5ed4-54c8-b882-7356a916ab3e
-- title:
--   Char Ker Sub: schr zero fst
-- statement:
--   The Char Ker Sub construction uses the schr zero fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicFunctionalVanishing.lean#L162-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicFunctionalVanishing.lean#L162-L165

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

theorem GlobalTheory.CharKerSub.schr_zero_fst {F : Type} [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ) {κ : Type} [Fintype κ]
    (w : κ → AF F) (φ : (κ → AF F) → ℂ) : schr ψ (0, w) φ = fun x => ψ (x ⬝ᵥ w) * φ x := by sorry
