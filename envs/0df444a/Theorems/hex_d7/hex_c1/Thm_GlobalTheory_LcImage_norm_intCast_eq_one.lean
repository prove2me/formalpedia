-- Prove2me | Theorems.hex_d7.hex_c1.Thm_GlobalTheory_LcImage_norm_intCast_eq_one
-- name    : GlobalTheory.LcImage.norm_intCast_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:05:53.107603+00:00
-- url     : https://prove2.me/theorems/d7c1a0f4-7b85-4f2c-9884-1147037e188b
-- title:
--   Lc Image: norm int Cast eq one
-- statement:
--   The Lc Image construction uses the norm int Cast eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMemTameDescentClassEqOfPowMem.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMemTameDescentClassEqOfPowMem.lean#L11-L15

import Mathlib
import Definitions.hex_69.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentMonodromyImageValuationStatement
import Definitions.hex_99.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowDivisibilityOfDescentDatumStatement
import Definitions.hex_9f.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemTameDescentClassEqOfPowMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LcImage
open PowerSeries GlobalTheory.BK GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction

theorem GlobalTheory.LcImage.norm_intCast_eq_one {K : Type} [NormedField K] (l : ℕ) [Fact l.Prime]
    [NormedAlgebra ℚ_[l] K] {u : ℤ} (hu : ¬ (l : ℤ) ∣ u) : ‖(u : K)‖ = 1 := by sorry
