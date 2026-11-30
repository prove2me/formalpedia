-- Prove2me | Theorems.hex_8f.hex_f7.Thm_GlobalTheory_NormSystemVanishing_unit_pow_ne_one
-- name    : GlobalTheory.NormSystemVanishing.unit_pow_ne_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:43:49.341863+00:00
-- url     : https://prove2.me/theorems/8ff76715-6a6f-4121-93c2-90b987a8e025
-- title:
--   Norm System Vanishing: unit pow ne one
-- statement:
--   The Norm System Vanishing construction uses the unit pow ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormCompatibleSystemFrobeniusEqZero.lean#L151-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormCompatibleSystemFrobeniusEqZero.lean#L151-L162

import Mathlib
import Definitions.hex_01.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormCompatibleSystemFrobeniusEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.NormSystemVanishing

theorem GlobalTheory.NormSystemVanishing.unit_pow_ne_one (l : ℕ) [hl : Fact l.Prime] (q : ℕ) (hq : Nat.Coprime q l) (h2 : 2 ≤ q)
    (B n : ℕ) (hB : 0 < B) (hn : q ^ B ≤ n) :
    (ZMod.unitOfCoprime q (Nat.Coprime.pow_right n hq)) ^ B ≠ 1 := by sorry
