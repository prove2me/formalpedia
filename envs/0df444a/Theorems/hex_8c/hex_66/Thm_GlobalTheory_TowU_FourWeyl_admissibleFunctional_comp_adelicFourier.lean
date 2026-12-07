-- Prove2me | Theorems.hex_8c.hex_66.Thm_GlobalTheory_TowU_FourWeyl_admissibleFunctional_comp_adelicFourier
-- name    : GlobalTheory.TowU.FourWeyl.admissibleFunctional_comp_adelicFourier
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:14:44.117926+00:00
-- url     : https://prove2.me/theorems/8c66449b-5d80-5917-9945-d74b0467c4a0
-- title:
--   Four Weyl: admissible Functional comp adelic Fourier
-- statement:
--   The Four Weyl construction uses the admissible Functional comp adelic Fourier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicFourierRealisesWeylElement.lean#L230-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicFourierRealisesWeylElement.lean#L230-L236

import Mathlib
import Definitions.hex_8c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DblActId
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_17.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzWeylFourier
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzLeviInverseTranspose
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_e9.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFourierRealisesWeylElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix Classical
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.TowU
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix
noncomputable section
open GlobalTheory GlobalTheory.TowU GlobalTheory.TowU.FourWeyl
open GlobalTheory.AdelicSvN.Weyl GlobalTheory.AdelicSvNLevi
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable [DecidableEq κ]
omit [DecidableEq κ]

theorem GlobalTheory.TowU.FourWeyl.admissibleFunctional_comp_adelicFourier {T : ((κ → AF F) → ℂ) →ₗ[ℂ] ((κ → AF F) → ℂ)} (hT : ∀ φ ∈ schA F κ, T φ = adelicFourierPi F φ)
    {l : ((κ → AF F) → ℂ) →ₗ[ℂ] ℂ} (hl : l ∈ (adeleClass F).adm κ) : l ∘ₗ T ∈ (adeleClass F).adm κ := by sorry
