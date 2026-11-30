-- Prove2me | Theorems.hex_83.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_FlagChange_exists_coeff_of_mem_step
-- name    : GlobalTheory.CompanionTheory.Ar.FlagChange.exists_coeff_of_mem_step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:37:19.062642+00:00
-- url     : https://prove2.me/theorems/83a2ec3c-055a-572f-872f-3f99333d58d7
-- title:
--   Flag Change: exists coeff of mem step
-- statement:
--   The Flag Change construction uses the exists coeff of mem step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenericFlagTriangularChange.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenericFlagTriangularChange.lean#L8-L18

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_b3.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFlagTriangularChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagChange
open GlobalTheory.CompanionTheory.Ar

theorem GlobalTheory.CompanionTheory.Ar.FlagChange.exists_coeff_of_mem_step {L Li : Type} [Field L] [AddCommGroup Li] [Module L Li] {r : ℕ}
    (g : Fin r → Li) (n : ℕ) (x : Li) (hx : x ∈ flagStep L g n) :
    ∃ c : Fin r → L, (∀ k : Fin r, n ≤ (k : ℕ) → c k = 0) ∧ x = ∑ k, c k • g k := by sorry
