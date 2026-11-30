-- Prove2me | Theorems.hex_d0.hex_57.Thm_GlobalTheory_T_iota_multi_ne_zero_of_lin_indep
-- name    : GlobalTheory.T.iota_multi_ne_zero_of_lin_indep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:29:16.298219+00:00
-- url     : https://prove2.me/theorems/d057397c-ea53-5b4b-a9cd-beac3ca79db6
-- title:
--   T: iota multi ne zero of lin indep
-- statement:
--   The T construction uses the iota multi ne zero of lin indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IotaMultiNeZeroOfLinIndepStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IotaMultiNeZeroOfLinIndepStatement.lean#L5-L6

import Mathlib
import Definitions.hex_99.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IotaMultiNeZeroOfLinIndep
import Mathlib
import Definitions.hex_bd.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IotaMultiNeZeroOfLinIndepStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.iota_multi_ne_zero_of_lin_indep : ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (n : ℕ) (e : Fin n → V), LinearIndependent Ω e → exteriorPower.ιMulti Ω n e ≠ 0 := by sorry
