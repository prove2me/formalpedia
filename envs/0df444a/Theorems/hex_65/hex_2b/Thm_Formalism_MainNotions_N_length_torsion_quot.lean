-- Prove2me | Theorems.hex_65.hex_2b.Thm_Formalism_MainNotions_N_length_torsion_quot
-- name    : Formalism.MainNotions.N.length_torsion_quot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:57:22.949544+00:00
-- url     : https://prove2.me/theorems/652bd988-3464-4d32-bc86-5ed89aea5970
-- title:
--   N: length torsion quot
-- statement:
--   The N construction uses the length torsion quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BaseLen.lean#L128-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BaseLen.lean#L128-L177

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

theorem Formalism.MainNotions.N.length_torsion_quot (T : Submodule O V) {n : ℕ} (b : Fin n → V)
    (hT : T = Submodule.span O (Set.range b)) (a : O) (ha : algebraMap O LL a ≠ 0) :
    Module.length O ↥(Submodule.torsionBy O (V ⧸ T) a) ≤ (n : ℕ∞) * Module.length O (O ⧸ Ideal.span {a}) := by sorry
