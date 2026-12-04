-- Prove2me | Theorems.hex_84.hex_2d.Thm_GlobalTheory_Orb_FubiniQuot_quotInt_eq_zero_of_fiber
-- name    : GlobalTheory.Orb.FubiniQuot.quotInt_eq_zero_of_fiber
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:46:10.743509+00:00
-- url     : https://prove2.me/theorems/842da708-19f7-5238-84be-89e7daf39c47
-- title:
--   Fubini Quot: quot Int eq zero of fiber
-- statement:
--   The Fubini Quot construction uses the quot Int eq zero of fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/QuotientMeasureFibration.lean#L102-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/QuotientMeasureFibration.lean#L102-L183

import Mathlib
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
import Definitions.hex_92.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasOrbIntTensorOfHasOrbInt
import Definitions.hex_50.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientMeasureFibration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.Orb GlobalTheory.Orb.FubiniQuot

theorem GlobalTheory.Orb.FubiniQuot.quotInt_eq_zero_of_fiber (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [SecondCountableTopology A] [LocallyCompactSpace A] [T2Space A] [MeasurableSpace A] [BorelSpace A] (B : Type)
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [SecondCountableTopology B] [LocallyCompactSpace B]
    [T2Space B] [MeasurableSpace B] [BorelSpace B] (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [SecondCountableTopology H] [LocallyCompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
    (e : A × B ≃ₜ* H) (TA : Subgroup A) (TB : Subgroup B) (T : Subgroup H)
    (hmem : ∀ a b, e (a, b) ∈ T ↔ a ∈ TA ∧ b ∈ TB) (hT : IsClosed (T : Set H)) (hcomm : IsMulCommutative T)
    (dh : Measure H) [dh.IsHaarMeasure] (dt : Measure T) [dt.IsHaarMeasure] (da : Measure A) [da.IsHaarMeasure]
    (ds : Measure TA) [ds.IsHaarMeasure] (φ : H → ℂ) (hi : LeftInv T φ)
    (hint : Integrable (descend T φ) (quotMeas T dt dh))
    (h0 : ∀ b, quotInt TA ds da (fun a => φ (e (a, b))) = 0) : quotInt T dt dh φ = 0 := by sorry
