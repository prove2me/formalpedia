-- Prove2me | Theorems.hex_79.hex_3a.Thm_GlobalTheory_Hk_sum_lam_zero_le_card_normPrimes
-- name    : GlobalTheory.Hk.sum_lam_zero_le_card_normPrimes
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:04:20.749792+00:00
-- url     : https://prove2.me/theorems/793a8625-8d25-54f2-9dcb-ff1c62defd72
-- title:
--   Hk: sum lam zero le card norm Primes
-- statement:
--   The Hk construction uses the sum lam zero le card norm Primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormPrimesImagQuadShortIntervalLowerBound.lean#L10-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormPrimesImagQuadShortIntervalLowerBound.lean#L10-L47

import Mathlib
import Definitions.hex_40.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LamIdealOfNotPrimePow
import Definitions.hex_8b.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrivialClassShortIntervalStatement
import Definitions.hex_19.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLFamRayStatement
import Definitions.hex_cf.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormPrimesImagQuadShortIntervalLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ArithmeticFunction MeasureTheory Filter Topology NumberField GlobalTheory.Hk GlobalTheory.Mem
open scoped Classical
open GlobalTheory GlobalTheory.Hk

theorem GlobalTheory.Hk.sum_lam_zero_le_card_normPrimes (𝓕 : LFam) (d M : ℕ)
    (hN : ∀ p : ℕ, p.Prime → 𝓕.lam 0 p ≠ 0 → GlobalTheory.Mem.An.NormOne d M p) (X Y : ℝ) (hY : 1 ≤ Y) :
    ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊Y⌋₊, 𝓕.lam 0 n ≤
      2 * Real.log Y * ((GlobalTheory.Mem.An.normPrimes d M X Y).card : ℝ) +
        2 * (Chebyshev.psi Y - Chebyshev.theta Y) := by sorry
