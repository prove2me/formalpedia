-- Prove2me | Theorems.hex_d3.hex_0b.Thm_GlobalTheory_SchwInt_iteratedFDeriv_integral_eq
-- name    : GlobalTheory.SchwInt.iteratedFDeriv_integral_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:05:12.914802+00:00
-- url     : https://prove2.me/theorems/d30b731c-fe8d-43bb-ad44-aa909a13b695
-- title:
--   Schw Int: iterated FDeriv integral eq
-- statement:
--   The Schw Int construction uses the iterated FDeriv integral eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedFDerivIntegralSchwartz.lean#L7-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedFDerivIntegralSchwartz.lean#L7-L59

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
import Definitions.hex_96.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivIntegralSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.SchwInt

theorem GlobalTheory.SchwInt.iteratedFDeriv_integral_eq {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Type} [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
    (μ : Measure P) [IsFiniteMeasureOnCompacts μ]
    (G : P → SchwartzMap V ℂ) (hG : Continuous G) (C : Set P) (hC : IsCompact C)
    (h0 : ∀ p ∉ C, G p = 0) :
    ∀ (n : ℕ) (x : V), iteratedFDeriv ℝ n (fun y => ∫ p, G p y ∂μ) x
      = ∫ p, iteratedFDeriv ℝ n (G p) x ∂μ := by sorry
