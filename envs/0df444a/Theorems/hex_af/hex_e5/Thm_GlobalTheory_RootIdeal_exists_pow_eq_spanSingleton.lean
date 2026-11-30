-- Prove2me | Theorems.hex_af.hex_e5.Thm_GlobalTheory_RootIdeal_exists_pow_eq_spanSingleton
-- name    : GlobalTheory.RootIdeal.exists_pow_eq_spanSingleton
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:59:05.730637+00:00
-- url     : https://prove2.me/theorems/afe507cd-f5d1-400f-a53a-09a5074d2c75
-- title:
--   Root Ideal: exists pow eq span Singleton
-- statement:
--   The Root Ideal construction uses the exists pow eq span Singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCountSpanSingletonEqMul.lean#L7-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCountSpanSingletonEqMul.lean#L7-L30

import Mathlib
import Definitions.hex_79.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCountSpanSingletonEqMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.RootIdeal

theorem GlobalTheory.RootIdeal.exists_pow_eq_spanSingleton (K : Type) [Field K] [NumberField K]
    (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (hJ : J ≠ 0) :
    ∃ (h : ℕ) (x : K), 0 < h ∧ x ≠ 0 ∧
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) x = J ^ h := by sorry
