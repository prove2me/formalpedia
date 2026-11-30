-- Prove2me | Theorems.hex_5f.hex_e8.Thm_GlobalTheory_ScalarAcyc_integral_fderiv_eq_zero
-- name    : GlobalTheory.ScalarAcyc.integral_fderiv_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:04:55.594872+00:00
-- url     : https://prove2.me/theorems/5fe83184-e02e-4495-a26d-466e0cf1a0bb
-- title:
--   Scalar Acyc: integral fderiv eq zero
-- statement:
--   The Scalar Acyc construction uses the integral fderiv eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicMetricSectionBound.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicMetricSectionBound.lean#L23-L27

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

theorem GlobalTheory.ScalarAcyc.integral_fderiv_eq_zero {g : ℕ} (M : Submodule ℤ (Fl g)) (D : Set (Fl g))
    (hDm : MeasurableSet D) (hDb : Bornology.IsBounded D)
    (hD : IsAddFundamentalDomain M.toAddSubgroup D volume) (F : Fl g → ℂ) (hF : ContDiff ℝ 1 F)
    (hper : ∀ l ∈ M, ∀ x, F (x + l) = F x) (y : Fl g) : ∫ x in D, fderiv ℝ F x y = 0 := by sorry
