-- Prove2me | Theorems.hex_91.hex_da.Thm_GlobalTheory_SchwClm_clm_integral_eq
-- name    : GlobalTheory.SchwClm.clm_integral_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:05:34.010498+00:00
-- url     : https://prove2.me/theorems/91dafa0b-23f8-444b-8d3b-55be47a7f71c
-- title:
--   Schw Clm: clm integral eq
-- statement:
--   The Schw Clm construction uses the clm integral eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzIntegralEqOfDerivs.lean#L73-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzIntegralEqOfDerivs.lean#L73-L135

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
import Definitions.hex_ad.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfDerivs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.SchwClm

theorem GlobalTheory.SchwClm.clm_integral_eq {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Type} [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
    (μ : Measure P) [IsFiniteMeasureOnCompacts μ]
    (G : P → SchwartzMap V ℂ) (hG : Continuous G) (C : Set P) (hCc : IsCompact C)
    (h0 : ∀ p ∉ C, G p = 0)
    (S : SchwartzMap V ℂ) (hS : ∀ (n : ℕ) (x : V), iteratedFDeriv ℝ n S x = ∫ p, iteratedFDeriv ℝ n (G p) x ∂μ)
    (l : SchwartzMap V ℂ →L[ℂ] ℂ) : l S = ∫ p, l (G p) ∂μ := by sorry
