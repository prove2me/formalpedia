-- Prove2me | Theorems.hex_a3.hex_c7.Thm_Formalism_MainNotions_N_length_le_of_span
-- name    : Formalism.MainNotions.N.length_le_of_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:57:12.338805+00:00
-- url     : https://prove2.me/theorems/a3c7c584-cc33-56e9-af25-9b6a280d27fb
-- title:
--   N: length le of span
-- statement:
--   The N construction uses the length le of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BaseLen.lean#L11-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BaseLen.lean#L11-L48

import Mathlib
import Definitions.hex_32.hex_a7.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseLen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
variable {O : Type} [CommRing O]

theorem Formalism.MainNotions.N.length_le_of_span {M : Type} [AddCommGroup M] [Module O M] {n : ℕ} (m : Fin n → M) (a : O)
    (hspan : Submodule.span O (Set.range m) = ⊤) (hk : ∀ i, a • m i = 0) :
    Module.length O M ≤ (n : ℕ∞) * Module.length O (O ⧸ Ideal.span {a}) := by sorry
