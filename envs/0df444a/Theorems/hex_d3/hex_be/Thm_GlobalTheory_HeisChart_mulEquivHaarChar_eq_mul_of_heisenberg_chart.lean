-- Prove2me | Theorems.hex_d3.hex_be.Thm_GlobalTheory_HeisChart_mulEquivHaarChar_eq_mul_of_heisenberg_chart
-- name    : GlobalTheory.HeisChart.mulEquivHaarChar_eq_mul_of_heisenberg_chart
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:37:06.516535+00:00
-- url     : https://prove2.me/theorems/d3beadee-0e75-558e-a3f5-9fe2c3c97c1b
-- title:
--   Heis Chart: mul Equiv Haar Char eq mul of heisenberg chart
-- statement:
--   The Heis Chart construction uses the mul Equiv Haar Char eq mul of heisenberg chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientMeasureFubiniLocallyCompact.lean#L9-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientMeasureFubiniLocallyCompact.lean#L9-L66

import Mathlib
import Definitions.hex_c2.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_MulEquivHaarCharEqOfChart
import Definitions.hex_b2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddEquivAddHaarCharProdCongr
import Definitions.hex_d0.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientMeasureFubiniLocallyCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.HeisChart

theorem GlobalTheory.HeisChart.mulEquivHaarChar_eq_mul_of_heisenberg_chart : ∀ (N V L : Type) [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [LocallyCompactSpace N] [T2Space N]
    [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [LocallyCompactSpace V] [T2Space V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    [AddCommGroup L] [TopologicalSpace L] [IsTopologicalAddGroup L] [LocallyCompactSpace L] [T2Space L]
    [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
    (χ : N ≃ₜ V × L) (ω : V → V → L), Continuous (fun p : V × V => ω p.1 p.2) →
    (∀ n₁ n₂ : N, χ (n₁ * n₂) = ((χ n₁).1 + (χ n₂).1, (χ n₁).2 + (χ n₂).2 + ω (χ n₁).1 (χ n₂).1)) →
    ∀ (φ : N ≃ₜ* N) (A : V ≃ₜ+ V) (Bl : L ≃ₜ+ L), (∀ n, χ (φ n) = (A (χ n).1, Bl (χ n).2)) →
      mulEquivHaarChar φ = addEquivAddHaarChar A * addEquivAddHaarChar Bl := by sorry
