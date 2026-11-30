-- Prove2me | Theorems.hex_4b.hex_fa.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_pow_dvd_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.IsIntegers.pow_dvd_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:45:17.967053+00:00
-- url     : https://prove2.me/theorems/4bfabd8a-b9c0-5238-9685-2887ec18f032
-- title:
--   Is Integers: pow dvd iff
-- statement:
--   The Is Integers construction uses the pow dvd iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/EpsilonPairingZeta.lean#L205-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/EpsilonPairingZeta.lean#L205-L218

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_8c.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_XiMulNu
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WittVector Ideal Matrix
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
open GlobalTheory.PDivGroup GlobalTheory.Sandwich
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
variable {p : ℕ} [Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra ℚ_[p] C]
  {O : Type} [CommRing O] [Algebra O C]

theorem GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.IsIntegers.pow_dvd_iff (H : IsIntegers O C) (n : ℕ) (a : O) :
    (p : O) ^ n ∣ a ↔ ‖algebraMap O C a‖ ≤ (p : ℝ)⁻¹ ^ n := by sorry
