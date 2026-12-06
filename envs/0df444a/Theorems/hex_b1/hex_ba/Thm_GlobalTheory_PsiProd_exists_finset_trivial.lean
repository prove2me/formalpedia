-- Prove2me | Theorems.hex_b1.hex_ba.Thm_GlobalTheory_PsiProd_exists_finset_trivial
-- name    : GlobalTheory.PsiProd.exists_finset_trivial
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:37:23.399054+00:00
-- url     : https://prove2.me/theorems/b1baa4fa-8aaf-53a0-ad33-7b4f8c5728e2
-- title:
--   Psi Prod: exists finset trivial
-- statement:
--   The Psi Prod construction uses the exists finset trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicAddCharEqArchimedeanMulFinprodLocal.lean#L32-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicAddCharEqArchimedeanMulFinprodLocal.lean#L32-L60

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_e1.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalAddCharComponentTrivialIntegersEventually
import Definitions.hex_6d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicAddCharEqArchimedeanMulFinprodLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
noncomputable section
open GlobalTheory GlobalTheory.PsiProd
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.PsiProd.exists_finset_trivial (ψ : AddChar (AF F) ℂ) (hψ : Continuous ψ) :
    ∃ I : Finset (HeightOneSpectrum (𝓞 F)), ∀ y : ∀ v : HeightOneSpectrum (𝓞 F), ↥(v.adicCompletionIntegers F),
      (∀ v ∈ I, y v = 0) → ψ (LinearMap.inr F (Ainf F) (Af F) (intFin y)) = 1 := by sorry
