-- Prove2me | Theorems.hex_70.hex_09.Thm_GlobalTheory_IdealComapPreimage_ideal_eq_comap
-- name    : GlobalTheory.IdealComapPreimage.ideal_eq_comap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:23:50.606833+00:00
-- url     : https://prove2.me/theorems/7009df90-dfa2-42be-a8e9-7b119081f396
-- title:
--   Ideal Comap Preimage: ideal eq comap
-- statement:
--   The Ideal Comap Preimage construction uses the ideal eq comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IdealEqComap.lean#L7-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IdealEqComap.lean#L7-L26

import Mathlib
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealEqComap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IdealComapPreimage
open IsDedekindDomain

theorem GlobalTheory.IdealComapPreimage.ideal_eq_comap {p : ℕ} (hp : Nat.Prime p)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : (p : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal) :
    v.asIdeal = Ideal.comap (Rat.ringOfIntegersEquiv : NumberField.RingOfIntegers ℚ →+* ℤ)
      (Ideal.span {(p : ℤ)}) := by sorry
