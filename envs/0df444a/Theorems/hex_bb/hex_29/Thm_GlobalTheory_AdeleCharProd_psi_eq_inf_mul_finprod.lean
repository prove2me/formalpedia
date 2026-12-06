-- Prove2me | Theorems.hex_bb.hex_29.Thm_GlobalTheory_AdeleCharProd_psi_eq_inf_mul_finprod
-- name    : GlobalTheory.AdeleCharProd.psi_eq_inf_mul_finprod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:24:27.402575+00:00
-- url     : https://prove2.me/theorems/bb29e15d-066b-578e-bb8e-36078cd8a9fc
-- title:
--   Adele Char Prod: psi eq inf mul finprod
-- statement:
--   The Adele Char Prod construction uses the psi eq inf mul finprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardAdditiveCharacterProductFormula.lean#L172-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardAdditiveCharacterProductFormula.lean#L172-L211

import Mathlib
import Definitions.hex_72.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualFor
import Definitions.hex_3d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdditiveCharacterProductFormula
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeylFour
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.AdeleCharProd

theorem GlobalTheory.AdeleCharProd.psi_eq_inf_mul_finprod : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsStd ψ →
    (∀ᶠ v in cofinite, PsiUnr ψ v) →
    ∀ a : AF F, ψ a = Complex.exp (-(2 * Real.pi * Complex.I) *
      (Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (evI F a) : ℝ)) * ∏ᶠ v, psiLoc ψ v (evFin F v a) := by sorry
