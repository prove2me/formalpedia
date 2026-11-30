-- Prove2me | Theorems.hex_d1.hex_68.Thm_GlobalTheory_IntegralNormLeOne_norm_le_one_of_isIntegral
-- name    : GlobalTheory.IntegralNormLeOne.norm_le_one_of_isIntegral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:02:33.239468+00:00
-- url     : https://prove2.me/theorems/d168ce14-ba81-5bdf-8edb-e178465fcf4f
-- title:
--   Integral Norm Le One: norm le one of is Integral
-- statement:
--   The Integral Norm Le One construction uses the norm le one of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ImportsAlt.lean#L7-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ImportsAlt.lean#L7-L40

import Mathlib
import Definitions.hex_29.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImportsAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntegralNormLeOne
open Polynomial

theorem GlobalTheory.IntegralNormLeOne.norm_le_one_of_isIntegral {l : ℕ} [inst : Fact (Nat.Prime l)] (x : PadicAlgCl l)
    (hx : IsIntegral ℤ_[l] x) : ‖x‖ ≤ (1 : ℝ) := by sorry
