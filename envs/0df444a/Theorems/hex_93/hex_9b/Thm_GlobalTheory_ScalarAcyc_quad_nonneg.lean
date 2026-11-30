-- Prove2me | Theorems.hex_93.hex_9b.Thm_GlobalTheory_ScalarAcyc_quad_nonneg
-- name    : GlobalTheory.ScalarAcyc.quad_nonneg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:05:10.302278+00:00
-- url     : https://prove2.me/theorems/939b6665-3216-458f-a691-2ec7eb3406f1
-- title:
--   Scalar Acyc: quad nonneg
-- statement:
--   The Scalar Acyc construction uses the quad nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicMetricSectionBound.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicMetricSectionBound.lean#L35-L38

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_4a.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodTorusFlatCoordsInverse
import Definitions.hex_d8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainOfIsLat
import Definitions.hex_b5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralFderivApplyEqZeroOfPeriodic
import Definitions.hex_e5.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfSetIntegralFundamentalDomainEqZero
import Definitions.hex_9a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelTwoImQuadNonneg
import Definitions.hex_65.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10OfRealEqMulLog
import Definitions.hex_a6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicMetricSectionBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ScalarAcyc

theorem GlobalTheory.ScalarAcyc.quad_nonneg {g : ℕ} (T : Matrix (Fin g) (Fin g) ℂ) (hT : GlobalTheory.IsSiegel T) (x : Fin g → ℂ) :
    (∑ a, ∑ c, ((2 : ℂ) • T.map fun t => (t.im : ℂ)) a c * (starRingEnd ℂ (x a) * x c)).im = 0 ∧
    0 ≤ (∑ a, ∑ c, ((2 : ℂ) • T.map fun t => (t.im : ℂ)) a c * (starRingEnd ℂ (x a) * x c)).re := by sorry
