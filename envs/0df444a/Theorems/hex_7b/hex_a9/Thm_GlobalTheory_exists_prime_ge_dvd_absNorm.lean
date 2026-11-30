-- Prove2me | Theorems.hex_7b.hex_a9.Thm_GlobalTheory_exists_prime_ge_dvd_absNorm
-- name    : GlobalTheory.exists_prime_ge_dvd_absNorm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:43:10.394337+00:00
-- url     : https://prove2.me/theorems/7ba9b0ee-57da-51ac-a022-33880c515010
-- title:
--   Global Theory: exists prime ge dvd abs Norm
-- statement:
--   The Global Theory construction uses the exists prime ge dvd abs Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CoprimeAbsNormCcKOfGIdx.lean#L8-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CoprimeAbsNormCcKOfGIdx.lean#L8-L22

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_9e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoprimeAbsNormCcKOfGIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField
open GlobalTheory

theorem GlobalTheory.exists_prime_ge_dvd_absNorm {S : Type*} [CommRing S] [IsDedekindDomain S]
    [Module.Free ℤ S] {p : ℕ} (hp : p.Prime) (I : Ideal S) (hI : I ≠ ⊥)
    (h : p ∣ Ideal.absNorm I) :
    ∃ P : Ideal S, P.IsPrime ∧ I ≤ P ∧ p ∣ Ideal.absNorm P := by sorry
