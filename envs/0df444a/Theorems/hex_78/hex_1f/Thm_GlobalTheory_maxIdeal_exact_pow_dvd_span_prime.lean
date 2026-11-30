-- Prove2me | Theorems.hex_78.hex_1f.Thm_GlobalTheory_maxIdeal_exact_pow_dvd_span_prime
-- name    : GlobalTheory.maxIdeal_exact_pow_dvd_span_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:33:34.168084+00:00
-- url     : https://prove2.me/theorems/781f973a-20f5-4095-805a-0a1aefc84136
-- title:
--   Global Theory: max Ideal exact pow dvd span prime
-- statement:
--   The Global Theory construction uses the max Ideal exact pow dvd span prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MaxIdealExactPowDvdSpanPrime.lean#L6-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MaxIdealExactPowDvdSpanPrime.lean#L6-L33

import Mathlib
import Definitions.hex_36.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxIdealExactPowDvdSpanPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory

theorem GlobalTheory.maxIdeal_exact_pow_dvd_span_prime : ∀ (L : Type) [Field L] [NumberField L] (l e : ℕ), l.Prime → ∀ (la : Ideal (𝓞 L)) [la.IsMaximal], ((l : ℕ) : 𝓞 L) ∈ la → ((l : ℕ) : 𝓞 L) ∉ la ^ (e + 1) → ∃ (e' : ℕ) (J : Ideal (𝓞 L)), 0 < e' ∧ e' ≤ e ∧ la ⊔ J = ⊤ ∧ Ideal.span {((l : ℕ) : 𝓞 L)} = la ^ e' * J := by sorry
