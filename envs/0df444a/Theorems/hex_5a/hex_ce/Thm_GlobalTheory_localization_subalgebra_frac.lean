-- Prove2me | Theorems.hex_5a.hex_ce.Thm_GlobalTheory_localization_subalgebra_frac
-- name    : GlobalTheory.localization_subalgebra_frac
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:33:30.958738+00:00
-- url     : https://prove2.me/theorems/5ace9fc6-8045-48e2-a8ed-608750b9e8ff
-- title:
--   Global Theory: localization subalgebra frac
-- statement:
--   The Global Theory construction uses the localization subalgebra frac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationSubalgebraFrac.lean#L6-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationSubalgebraFrac.lean#L6-L53

import Mathlib
import Definitions.hex_4d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationSubalgebraFrac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.localization_subalgebra_frac :
  ∀ (R B : Type) [CommRing R] [CommRing B] [Algebra R B] (Q : Ideal B) [Q.IsPrime] (C : Subalgebra R B), (∀ c ∈ C, ∀ t : B, t ∉ Q → t * c = 0 → ∃ s ∈ C, s ∉ Q ∧ s * c = 0) → ∃ V : Subalgebra R (Localization.AtPrime Q), (∀ x : Localization.AtPrime Q, x ∈ V ↔ ∃ a ∈ C, ∃ s ∈ C, s ∉ Q ∧ x * algebraMap B (Localization.AtPrime Q) s = algebraMap B (Localization.AtPrime Q) a) ∧ Nonempty (Localization.AtPrime (Q.comap (C.val : C →ₐ[R] B)) ≃ₐ[R] V) := by sorry
