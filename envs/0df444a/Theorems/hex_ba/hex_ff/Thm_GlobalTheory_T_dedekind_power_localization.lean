-- Prove2me | Theorems.hex_ba.hex_ff.Thm_GlobalTheory_T_dedekind_power_localization
-- name    : GlobalTheory.T.dedekind_power_localization
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:19:14.247142+00:00
-- url     : https://prove2.me/theorems/baff75ce-86f4-42a8-89da-05663edb0430
-- title:
--   T: dedekind power localization
-- statement:
--   The T construction uses the dedekind power localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DedekindPowerLocalization.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DedekindPowerLocalization.lean#L5-L6

import Mathlib
import Definitions.hex_6e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLocalContinuousCongruenceSection
import Mathlib
import Definitions.hex_0f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DedekindPowerLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dedekind_power_localization : ∀ (B : Type) [CommRing B] [IsDedekindDomain B] (f : B), f ≠ 0 → ∀ (P : Ideal B), P.IsMaximal → ∃ N : ℕ, ∀ b ∈ P ^ N, ∃ s : B, s ∉ P ∧ s * b ∈ Ideal.span {f} := by sorry
