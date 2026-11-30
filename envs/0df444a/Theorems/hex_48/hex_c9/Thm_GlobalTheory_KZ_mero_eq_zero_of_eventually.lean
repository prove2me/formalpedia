-- Prove2me | Theorems.hex_48.hex_c9.Thm_GlobalTheory_KZ_mero_eq_zero_of_eventually
-- name    : GlobalTheory.KZ.mero_eq_zero_of_eventually
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:41:40.956304+00:00
-- url     : https://prove2.me/theorems/48c95f33-654b-58d6-8e42-0f6f77b9198e
-- title:
--   KZ: mero eq zero of eventually
-- statement:
--   The KZ construction uses the mero eq zero of eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AnMeromorphicAtUpperHalfPlane.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AnMeromorphicAtUpperHalfPlane.lean#L13-L16

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_97.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AnMeromorphicAtUpperHalfPlane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.KZ
open Filter Topology
open GlobalTheory GlobalTheory.KZ

theorem GlobalTheory.KZ.mero_eq_zero_of_eventually {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a Hs) {τ : ℂ} (hτ : τ ∈ Hs)
    (h : a =ᶠ[𝓝 τ] 0) : (a : Mero) = 0 := by sorry
