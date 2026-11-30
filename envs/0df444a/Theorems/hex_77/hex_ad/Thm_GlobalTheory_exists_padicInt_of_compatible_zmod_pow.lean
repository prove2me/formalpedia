-- Prove2me | Theorems.hex_77.hex_ad.Thm_GlobalTheory_exists_padicInt_of_compatible_zmod_pow
-- name    : GlobalTheory.exists_padicInt_of_compatible_zmod_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:25:49.481798+00:00
-- url     : https://prove2.me/theorems/77ada9bb-1dca-57e8-96ef-4d87dada881f
-- title:
--   Global Theory: exists padic Int of compatible zmod pow
-- statement:
--   The Global Theory construction uses the exists padic Int of compatible zmod pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPadicIntOfCompatibleZmodPow.lean#L5-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPadicIntOfCompatibleZmodPow.lean#L5-L22

import Mathlib
import Definitions.hex_f4.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPadicIntOfCompatibleZmodPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.exists_padicInt_of_compatible_zmod_pow :
    ∀ (p : ℕ) [Fact p.Prime] (c : ∀ n : ℕ, ZMod (p ^ n)),
      (∀ n₁ n₂ (h : n₁ ≤ n₂), ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n₁)) (c n₂) = c n₁) →
      ∃ z : ℤ_[p], ∀ n, PadicInt.toZModPow n z = c n := by sorry
