-- Prove2me | Theorems.hex_6e.hex_2a.Thm_GlobalTheory_NormSystemVanishing_fixed_of_dvd
-- name    : GlobalTheory.NormSystemVanishing.fixed_of_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:41:55.935924+00:00
-- url     : https://prove2.me/theorems/6e2a0b05-5737-411a-912b-90cd211cc22e
-- title:
--   Norm System Vanishing: fixed of dvd
-- statement:
--   The Norm System Vanishing construction uses the fixed of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormCompatibleSystemFrobeniusEqZero.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormCompatibleSystemFrobeniusEqZero.lean#L45-L51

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

theorem GlobalTheory.NormSystemVanishing.fixed_of_dvd {O H : Type} [CommRing O] [AddCommGroup H] [Module O H]
    (ψ : Module.End O H) (m : H) {p n : ℕ} (hm : (ψ ^ p) m = m) (h : p ∣ n) :
    (ψ ^ n) m = m := by sorry
