-- Prove2me | Theorems.hex_85.hex_76.Thm_P2M_GlobalTheory_CompanionTheory_Exterior__Multi_ne_zero_of_linearIndependent_ffa6af494048
-- name    : P2M_GlobalTheory_CompanionTheory_Exterior__Multi_ne_zero_of_linearIndependent_ffa6af494048
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:26:12.920787+00:00
-- url     : https://prove2.me/theorems/85768447-2e2b-41e3-bed1-401d14322318
-- title:
--   P2 M Global Theory Companion Theory Exterior  Multi ne zero of linear Independent ffa6af494048: P2 M Global Theory Companion Theory Exterior  Multi ne zero of linear Independent ffa6af494048
-- statement:
--   The P2 M Global Theory Companion Theory Exterior  Multi ne zero of linear Independent ffa6af494048 construction uses the P2 M Global Theory Companion Theory Exterior  Multi ne zero of linear Independent ffa6af494048 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IotaMultiNeZeroOfLinIndep.lean#L5-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IotaMultiNeZeroOfLinIndep.lean#L5-L28

import Mathlib
import Definitions.hex_99.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IotaMultiNeZeroOfLinIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Exterior

theorem P2M_GlobalTheory_CompanionTheory_Exterior__Multi_ne_zero_of_linearIndependent_ffa6af494048 :
    ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (n : ℕ) (e : Fin n → V),
      LinearIndependent Ω e → exteriorPower.ιMulti Ω n e ≠ 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Exterior».«ιMulti_ne_zero_of_linearIndependent» := P2M_GlobalTheory_CompanionTheory_Exterior__Multi_ne_zero_of_linearIndependent_ffa6af494048
