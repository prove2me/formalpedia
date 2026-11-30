-- Prove2me | Theorems.hex_d3.hex_2b.Thm_GlobalTheory_IdealPowerCoefficients_pow_le_coeffIdeal
-- name    : GlobalTheory.IdealPowerCoefficients.pow_le_coeffIdeal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T17:03:47.789207+00:00
-- url     : https://prove2.me/theorems/d32b5d83-2533-45e0-bf67-cf55532a0779
-- title:
--   Ideal Power Coefficients: pow le coeff Ideal
-- statement:
--   The Ideal Power Coefficients construction uses the pow le coeff Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/MemPowIffCoeffMem.lean#L74-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/MemPowIffCoeffMem.lean#L74-L84

import Mathlib
import Definitions.hex_06.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MemPowIffCoeffMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u_1 u_2
open GlobalTheory GlobalTheory.IdealPowerCoefficients
open MvPowerSeries Finsupp
variable {R : Type u_1} [CommRing R] {κ : Type u_2}

theorem GlobalTheory.IdealPowerCoefficients.pow_le_coeffIdeal (I : Ideal R) (n : ℕ) :
    (Ideal.map C I ⊔ Ideal.span (Set.range X)) ^ n ≤ coeffIdeal (κ := κ) I n := by sorry
