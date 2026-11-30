-- Prove2me | Theorems.hex_87.hex_95.Thm_Formalism_MainNotions_N_length_le_of_killed
-- name    : Formalism.MainNotions.N.length_le_of_killed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:58:22.218064+00:00
-- url     : https://prove2.me/theorems/8795d510-ee65-50fb-b5ea-f8bd7486e306
-- title:
--   N: length le of killed
-- statement:
--   The N construction uses the length le of killed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BaseLen.lean#L179-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BaseLen.lean#L179-L194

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
variable {O LL V : Type} [CommRing O] [Field LL] [Algebra O LL] [AddCommGroup V] [Module LL V] [Module O V]
  [IsScalarTower O LL V]

theorem Formalism.MainNotions.N.length_le_of_killed (T : Submodule O V) {n : ℕ} (b : Fin n → V)
    (hT : T = Submodule.span O (Set.range b)) (a : O) (ha : algebraMap O LL a ≠ 0) (c : ℕ)
    (W : Submodule O (V ⧸ T)) (hW : ∀ x ∈ W, a ^ c • x = 0) :
    Module.length O ↥W ≤ (n : ℕ∞) * (c : ℕ∞) * Module.length O (O ⧸ Ideal.span {a}) := by sorry
