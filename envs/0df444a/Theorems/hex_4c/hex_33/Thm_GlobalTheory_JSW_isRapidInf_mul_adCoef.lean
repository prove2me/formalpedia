-- Prove2me | Theorems.hex_4c.hex_33.Thm_GlobalTheory_JSW_isRapidInf_mul_adCoef
-- name    : GlobalTheory.JSW.isRapidInf_mul_adCoef
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:12:29.144064+00:00
-- url     : https://prove2.me/theorems/4c331d71-0a04-5078-88fa-1173c961608c
-- title:
--   JSW: is Rapid Inf mul ad Coef
-- statement:
--   The JSW construction uses the is Rapid Inf mul ad Coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RapidlyDecreasingKernelMulAdjointConjCoefficient.lean#L50-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RapidlyDecreasingKernelMulAdjointConjCoefficient.lean#L50-L115

import Mathlib
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_81.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RapidlyDecreasingKernelMulAdjointConjCoefficient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW
open GlobalTheory GlobalTheory.JSW
open RapidCoef

theorem GlobalTheory.JSW.isRapidInf_mul_adCoef : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (X : Type)
    [MeasurableSpace X] (ν : Measure X) (k : X → ℂ) (γ : X → GL (Fin a) (Cinf E)), IsRapidInf ν k γ →
      ∀ p, IsRapidInf ν (fun x => k x * adCoef (γ x) p) γ := by sorry
