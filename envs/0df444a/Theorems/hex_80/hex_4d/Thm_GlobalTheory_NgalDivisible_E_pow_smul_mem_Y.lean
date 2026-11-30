-- Prove2me | Theorems.hex_80.hex_4d.Thm_GlobalTheory_NgalDivisible_E_pow_smul_mem_Y
-- name    : GlobalTheory.NgalDivisible.E_pow_smul_mem_Y
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:27:13.532158+00:00
-- url     : https://prove2.me/theorems/804d3742-86f4-5156-b24f-e881a90d72b5
-- title:
--   Ngal Divisible: E pow smul mem Y
-- statement:
--   The Ngal Divisible construction uses the E pow smul mem Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowDivisibilityOfDescentDatum.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowDivisibilityOfDescentDatum.lean#L38-L40

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_af.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowDivisibilityOfDescentDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.NgalDivisible
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Fact l.Prime]
  [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] {η H : ℕ}
variable (D : BKDat O K l e a ι η H)

theorem GlobalTheory.NgalDivisible.E_pow_smul_mem_Y (j : ℕ) {y : Vec K a ι} (hy : y ∈ D.Y) : E K l e ^ j • y ∈ D.Y := by sorry
