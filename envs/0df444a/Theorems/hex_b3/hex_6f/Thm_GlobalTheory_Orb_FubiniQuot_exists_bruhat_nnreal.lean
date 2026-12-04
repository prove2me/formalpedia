-- Prove2me | Theorems.hex_b3.hex_6f.Thm_GlobalTheory_Orb_FubiniQuot_exists_bruhat_nnreal
-- name    : GlobalTheory.Orb.FubiniQuot.exists_bruhat_nnreal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:01:34.480335+00:00
-- url     : https://prove2.me/theorems/b36f7641-03bf-508b-a831-c00f42ce184d
-- title:
--   Fubini Quot: exists bruhat nnreal
-- statement:
--   The Fubini Quot construction uses the exists bruhat nnreal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/QuotientMeasureFibration.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/QuotientMeasureFibration.lean#L12-L21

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

theorem GlobalTheory.Orb.FubiniQuot.exists_bruhat_nnreal {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [SecondCountableTopology A] [LocallyCompactSpace A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
    {TA : Subgroup A} (hA : IsClosed (TA : Set A)) (ds : Measure TA) [ds.IsHaarMeasure] [ds.IsMulRightInvariant] :
    ∃ b : A → ℝ≥0, Measurable b ∧ ∀ a, ∫⁻ s : TA, (b (s * a) : ℝ≥0∞) ∂ds = 1 := by sorry
