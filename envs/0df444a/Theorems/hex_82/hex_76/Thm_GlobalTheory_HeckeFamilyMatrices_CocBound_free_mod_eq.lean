-- Prove2me | Theorems.hex_82.hex_76.Thm_GlobalTheory_HeckeFamilyMatrices_CocBound_free_mod_eq
-- name    : GlobalTheory.HeckeFamilyMatrices.CocBound.free_mod_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:16:22.143227+00:00
-- url     : https://prove2.me/theorems/8276e871-a03d-5968-8cbb-bfbaca49d991
-- title:
--   Coc Bound: free mod eq
-- statement:
--   The Coc Bound construction uses the free mod eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinrankTwistedLeftInvariantMulOfFreeAction.lean#L8-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinrankTwistedLeftInvariantMulOfFreeAction.lean#L8-L30

import Mathlib
import Definitions.hex_cf.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTwInv
import Definitions.hex_ea.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankTwistedLeftInvariantMulOfFreeAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CocBound

theorem GlobalTheory.HeckeFamilyMatrices.CocBound.free_mod_eq {G : Type} [Group G] (Γ : Subgroup G) (g : G) (m : ℕ) (hm : 0 < m)
    (hg : g ^ m = 1) (hfree : ∀ (x : G) (k : ℕ), 0 < k → k < m → x * g ^ k * x⁻¹ ∉ Γ)
    (a γ γ' : G) (hγ : γ ∈ Γ) (hγ' : γ' ∈ Γ) (i j : ℕ)
    (h : γ * a * g ^ i = γ' * a * g ^ j) : i % m = j % m := by sorry
