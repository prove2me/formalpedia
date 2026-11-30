-- Prove2me | Theorems.hex_80.hex_99.Thm_GlobalTheory_T_exists_subalgebra_atPrime_fractions_equiv
-- name    : GlobalTheory.T.exists_subalgebra_atPrime_fractions_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:21:04.726743+00:00
-- url     : https://prove2.me/theorems/80997d02-d690-4b91-84b0-348b9b1e8893
-- title:
--   T: exists subalgebra at Prime fractions equiv
-- statement:
--   The T construction uses the exists subalgebra at Prime fractions equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationSubalgebraFracStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationSubalgebraFracStatement.lean#L5-L6

import Mathlib
import Definitions.hex_4d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationSubalgebraFrac
import Definitions.hex_a3.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationSubalgebraFracStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_subalgebra_atPrime_fractions_equiv : ∀ (R B : Type) [CommRing R] [CommRing B] [Algebra R B] (Q : Ideal B) [Q.IsPrime] (C : Subalgebra R B), (∀ c ∈ C, ∀ t : B, t ∉ Q → t * c = 0 → ∃ s ∈ C, s ∉ Q ∧ s * c = 0) → ∃ V : Subalgebra R (Localization.AtPrime Q), (∀ x : Localization.AtPrime Q, x ∈ V ↔ ∃ a ∈ C, ∃ s ∈ C, s ∉ Q ∧ x * algebraMap B (Localization.AtPrime Q) s = algebraMap B (Localization.AtPrime Q) a) ∧ Nonempty (Localization.AtPrime (Q.comap (C.val : C →ₐ[R] B)) ≃ₐ[R] V) := by sorry
