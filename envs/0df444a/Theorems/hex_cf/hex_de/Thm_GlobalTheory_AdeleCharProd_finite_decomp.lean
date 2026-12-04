-- Prove2me | Theorems.hex_cf.hex_de.Thm_GlobalTheory_AdeleCharProd_finite_decomp
-- name    : GlobalTheory.AdeleCharProd.finite_decomp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:23:48.508121+00:00
-- url     : https://prove2.me/theorems/cfde829d-e628-5c3d-b8ad-3d64a8f160d4
-- title:
--   Adele Char Prod: finite decomp
-- statement:
--   The Adele Char Prod construction uses the finite decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardAdditiveCharacterProductFormula.lean#L113-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardAdditiveCharacterProductFormula.lean#L113-L153

import Mathlib
import Definitions.hex_72.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualFor
import Definitions.hex_3d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdditiveCharacterProductFormula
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
variable {F : Type} [Field F] [NumberField F]
open Classical

theorem GlobalTheory.AdeleCharProd.finite_decomp (ψ : AddChar (AF F) ℂ) (hunr : ∀ᶠ v in cofinite, PsiUnr ψ v) (x : Af F) :
    ∃ (S : Finset (HeightOneSpectrum (𝓞 F)))
      (q : ∀ v : HeightOneSpectrum (𝓞 F), HeightOneSpectrum.adicCompletionIntegers F v),
      (∀ v, PsiUnr ψ v ∨ q v = 0) ∧ (∀ v ∉ S, PsiUnr ψ v ∧ x v ∈ HeightOneSpectrum.adicCompletionIntegers F v) ∧
      x = ofInt q + ∑ v ∈ S, singleFin v (x v) := by sorry
