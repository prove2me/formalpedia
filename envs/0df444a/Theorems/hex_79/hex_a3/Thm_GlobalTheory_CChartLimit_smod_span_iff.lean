-- Prove2me | Theorems.hex_79.hex_a3.Thm_GlobalTheory_CChartLimit_smod_span_iff
-- name    : GlobalTheory.CChartLimit.smod_span_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:15:21.733259+00:00
-- url     : https://prove2.me/theorems/79a32f8e-1b4e-58b3-8462-122a20d1c0e9
-- title:
--   CChart Limit: smod span iff
-- statement:
--   The CChart Limit construction uses the smod span iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeriesOfCompatible.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeriesOfCompatible.lean#L9-L11

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_70.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNaturaStatement
import Definitions.hex_4f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeriesOfCompatible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct
open GlobalTheory GlobalTheory.CChartLimit

theorem GlobalTheory.CChartLimit.smod_span_iff {R : Type} [CommRing R] (a x y : R) (n : ℕ) :
    x ≡ y [SMOD ((Ideal.span {a}) ^ n • ⊤ : Submodule R R)] ↔ a ^ n ∣ x - y := by sorry
