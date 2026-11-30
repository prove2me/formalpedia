-- Prove2me | Theorems.hex_c5.hex_38.Thm_Formalism_MainNotions_N_CylinderCountFamily_family_count_of_uniform_local
-- name    : Formalism.MainNotions.N.CylinderCountFamily.family_count_of_uniform_local
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:27:17.730393+00:00
-- url     : https://prove2.me/theorems/c5385fa0-d38a-54c5-80e1-0ade70cce12c
-- title:
--   Cylinder Count Family: family count of uniform local
-- statement:
--   The Cylinder Count Family construction uses the family count of uniform local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/JCount.lean#L167-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/JCount.lean#L167-L197

import Definitions.hex_00.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_CylinderCountFamily
import Definitions.hex_e3.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.CylinderCountFamily
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Formalism.MainNotions.FamilyNumericLemmas Filter Topology Polynomial
variable (D : D7) {Dall Dgood : ℕ}

theorem Formalism.MainNotions.N.CylinderCountFamily.family_count_of_uniform_local {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (J : ∀ x, Fm.Ix x → Type) (Dall Dgood : ∀ x i, J x i → ℕ)
    (A : ∀ x (i : Fm.Ix x) (ι : J x i), AllRowsAt (Fm.D x i) (Dall x i ι) (Dgood x i ι)) (hL : LocU Fm J A) :
    FamilyDeficitBoundOfUniformAdmissibility Fm J Dall Dgood A := by sorry
