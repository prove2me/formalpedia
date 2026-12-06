-- Prove2me | Theorems.hex_93.hex_14.Thm_GlobalTheory_PsiLocNontriv_exists_psiLoc_ne_one
-- name    : GlobalTheory.PsiLocNontriv.exists_psiLoc_ne_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:54:34.928578+00:00
-- url     : https://prove2.me/theorems/93145118-866b-5669-a7ab-61fc87319768
-- title:
--   Psi Loc Nontriv: exists psi Loc ne one
-- statement:
--   The Psi Loc Nontriv construction uses the exists psi Loc ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardCharacterNontrivialAtFinitePlace.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardCharacterNontrivialAtFinitePlace.lean#L8-L15

import Mathlib
import Definitions.hex_a0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisFin
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_a8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterNontrivialAtFinitePlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.FinHeis
open GlobalTheory GlobalTheory.PsiLocNontriv

theorem GlobalTheory.PsiLocNontriv.exists_psiLoc_ne_one : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsStd ψ →
    ∀ v : HeightOneSpectrum (𝓞 F), ∃ t : Fv F v, psiLoc ψ v t ≠ 1 := by sorry
