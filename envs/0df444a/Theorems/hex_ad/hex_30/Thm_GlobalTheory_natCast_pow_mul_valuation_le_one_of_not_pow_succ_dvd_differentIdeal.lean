-- Prove2me | Theorems.hex_ad.hex_30.Thm_GlobalTheory_natCast_pow_mul_valuation_le_one_of_not_pow_succ_dvd_differentIdeal
-- name    : GlobalTheory.natCast_pow_mul_valuation_le_one_of_not_pow_succ_dvd_differentIdeal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:33:56.252139+00:00
-- url     : https://prove2.me/theorems/ad308396-f6d5-445c-8dab-f8ae07ecf89e
-- title:
--   Global Theory: nat Cast pow mul valuation le one of not pow succ dvd different Ideal
-- statement:
--   The Global Theory construction uses the nat Cast pow mul valuation le one of not pow succ dvd different Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NatCastPowMulValuationLeOneOfNotPowSuccDvdDiffer.lean#L7-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NatCastPowMulValuationLeOneOfNotPowSuccDvdDiffer.lean#L7-L38

import Mathlib
import Definitions.hex_1d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastPowMulValuationLeOneOfNotPowSuccDvdDiffer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Classical
open GlobalTheory

theorem GlobalTheory.natCast_pow_mul_valuation_le_one_of_not_pow_succ_dvd_differentIdeal :
    ∀ (l c : ℕ) (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
      (la : HeightOneSpectrum (𝓞 L)), ((l : ℕ) : 𝓞 L) ∈ la.asIdeal →
      ¬ la.asIdeal ^ (c + 1) ∣ differentIdeal (𝓞 K) (𝓞 L) →
      ∀ y : L, (∀ d ∈ differentIdeal (𝓞 K) (𝓞 L), la.valuation L (y * (d : L)) ≤ 1) →
        la.valuation L ((l : L) ^ c * y) ≤ 1 := by sorry
