-- Prove2me | Theorems.hex_c2.hex_3f.Thm_GlobalTheory_ConjRelDbl_adm_of_box
-- name    : GlobalTheory.ConjRelDbl.adm_of_box
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:35:56.959529+00:00
-- url     : https://prove2.me/theorems/c23f9cdc-7b24-5280-bfd1-688700d4c659
-- title:
--   Conj Rel Dbl: adm of box
-- statement:
--   The Conj Rel Dbl construction uses the adm of box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairRestrictionGaussian.lean#L118-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairRestrictionGaussian.lean#L118-L159

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAddCharIsStandardCharOfAdmissibleCM
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_ac.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzNe
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_d4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairConverseStatement
import Definitions.hex_d9.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTensorLeftFactorStatement
import Definitions.hex_0c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleConjFunctionalStatement
import Definitions.hex_39.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairRestrictionGaussian
import Theorems.hex_5c.hex_f2.Thm_GlobalTheory_DblEval_conjLin_apply
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm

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
open GlobalTheory GlobalTheory.ConjRelDbl
open GlobalTheory.DblEval (conjLin conjLin_apply)
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.ConjRelDbl.adm_of_box {κ κ₁ κ' κ₁' : Type} [Fintype κ] [Fintype κ₁] [Fintype κ'] [Fintype κ₁']
    (Ed : ((κ ⊕ κ' → AF F) → ℂ) →ₗ[ℂ] ((κ₁ ⊕ κ₁' → AF F) → ℂ)) (e₁ : ((κ → AF F) → ℂ) →ₗ[ℂ] ((κ₁ → AF F) → ℂ))
    (e₂ : ((κ' → AF F) → ℂ) →ₗ[ℂ] ((κ₁' → AF F) → ℂ))
    (hadm : ∀ l ∈ (adeleClass F).adm (κ₁ ⊕ κ₁'), l ∘ₗ Ed ∈ (adeleClass F).adm (κ ⊕ κ'))
    (hbox : ∀ φ₁ ∈ schA F κ, ∀ φ₂ ∈ schA F κ', Ed (boxFun φ₁ φ₂) = boxFun (e₁ φ₁) (e₂ φ₂))
    (hne : ∃ φ ∈ schA F κ, e₁ φ ≠ 0) :
    ∀ l ∈ (adeleClass F).adm κ₁', l ∘ₗ e₂ ∈ (adeleClass F).adm κ' := by sorry
