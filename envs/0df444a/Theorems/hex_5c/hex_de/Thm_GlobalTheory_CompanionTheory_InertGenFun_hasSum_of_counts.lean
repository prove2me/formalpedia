-- Prove2me | Theorems.hex_5c.hex_de.Thm_GlobalTheory_CompanionTheory_InertGenFun_hasSum_of_counts
-- name    : GlobalTheory.CompanionTheory.InertGenFun.hasSum_of_counts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T17:01:39.735546+00:00
-- url     : https://prove2.me/theorems/5cdee60b-2a9d-443a-8671-1dfb81c024e9
-- title:
--   Inert Gen Fun: has Sum of counts
-- statement:
--   The Inert Gen Fun construction uses the has Sum of counts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/GeneratingFunctionIdentity.lean#L46-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/GeneratingFunctionIdentity.lean#L46-L118

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_34.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_GeneratingFunctionIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.InertZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertGenFun

theorem GlobalTheory.CompanionTheory.InertGenFun.hasSum_of_counts {ι : Type} (g : ι → ℕ) (A : ℕ → ℕ) (hA : ∀ j, A j ≠ 0)
    (hc : ∀ j, Nat.card {i // g i ≤ j} = A j) (X s : ℂ)
    (hT : HasSum (fun j : ℕ => (A j : ℂ) * X ^ j) s) :
    HasSum (fun i => X ^ g i) ((1 - X) * s) := by sorry
