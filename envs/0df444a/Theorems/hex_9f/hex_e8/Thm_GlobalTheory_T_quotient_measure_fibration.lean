-- Prove2me | Theorems.hex_9f.hex_e8.Thm_GlobalTheory_T_quotient_measure_fibration
-- name    : GlobalTheory.T.quotient_measure_fibration
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:42:07.288258+00:00
-- url     : https://prove2.me/theorems/9fe88015-1634-5ba0-a2fd-eec9929ad73f
-- title:
--   T: quotient measure fibration
-- statement:
--   The T construction uses the quotient measure fibration property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/QuotientMeasureFibrationStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/QuotientMeasureFibrationStatement.lean#L6-L7

import Mathlib
import Definitions.hex_50.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientMeasureFibration
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
import Definitions.hex_3c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientMeasureFibrationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.quotient_measure_fibration : ∀ (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [SecondCountableTopology A] [LocallyCompactSpace A] [T2Space A] [MeasurableSpace A] [BorelSpace A] (B : Type) [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [SecondCountableTopology B] [LocallyCompactSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B] (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H] [LocallyCompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H] (e : A × B ≃ₜ* H) (TA : Subgroup A) (TB : Subgroup B) (T : Subgroup H), (∀ a b, e (a, b) ∈ T ↔ a ∈ TA ∧ b ∈ TB) → IsClosed (T : Set H) → IsMulCommutative T → ∀ (dh : Measure H) [dh.IsHaarMeasure] (dt : Measure T) [dt.IsHaarMeasure] (da : Measure A) [da.IsHaarMeasure] (ds : Measure TA) [ds.IsHaarMeasure] (φ : H → ℂ), LeftInv T φ → Integrable (descend T φ) (quotMeas T dt dh) → (∀ b, quotInt TA ds da (fun a => φ (e (a, b))) = 0) → quotInt T dt dh φ = 0 := by sorry
