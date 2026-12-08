-- Prove2me | Theorems.hex_88.hex_e4.Thm_GlobalTheory_VacFix_schr_indicator
-- name    : GlobalTheory.VacFix.schr_indicator
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T22:25:50.574561+00:00
-- url     : https://prove2.me/theorems/88e47422-e17a-535c-ac20-0807951eaba8
-- title:
--   Vac Fix: schr indicator
-- statement:
--   The Vac Fix construction uses the schr indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOperatorFixesIntegralIndicator.lean#L20-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOperatorFixesIntegralIndicator.lean#L20-L41

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_75.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterAlmostUnramified
import Definitions.hex_2b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorFixesIntegralIndicator
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2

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
open GlobalTheory GlobalTheory.VacFix
open scoped GlobalTheory.VacAny
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.VacFix.schr_indicator {κ : Type} [Fintype κ] (v : Pl F) (ψ₀ : AddChar (Fv F v) ℂ)
    (hψ : ∀ y ∈ v.adicCompletionIntegers F, ψ₀ y = 1) (h2 : ⅟(2 : Fv F v) ∈ v.adicCompletionIntegers F)
    (w : (κ → Fv F v) × (κ → Fv F v)) (h1 : ∀ k, w.1 k ∈ v.adicCompletionIntegers F)
    (h2' : ∀ k, w.2 k ∈ v.adicCompletionIntegers F) :
    schr ψ₀ w (Set.indicator {x : κ → Fv F v | ∀ i, x i ∈ v.adicCompletionIntegers F} 1) =
      Set.indicator {x : κ → Fv F v | ∀ i, x i ∈ v.adicCompletionIntegers F} 1 := by sorry
