-- Prove2me | Theorems.hex_b5.hex_81.Thm_Formalism_MainNotions_ArithmeticCylinders_labelCountSpace_toAt_of_labelCountGoodInjective
-- name    : Formalism.MainNotions.ArithmeticCylinders.labelCountSpace_toAt_of_labelCountGoodInjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:00:57.445506+00:00
-- url     : https://prove2.me/theorems/b5819898-9655-5b5e-8c7d-248633ffbb4e
-- title:
--   Arithmetic Cylinders: label Count Space to At of label Count Good Injective
-- statement:
--   The Arithmetic Cylinders construction uses the label Count Space to At of label Count Good Injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CylinderCountFamily.lean#L91-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CylinderCountFamily.lean#L91-L91

import Definitions.hex_e6.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_FamilyStatementsLocal
import Definitions.hex_05.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalShareBounds
import Definitions.hex_c7.hex_2a.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_SqfCounts
import Definitions.hex_00.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_CylinderCountFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders
open Formalism.BasicNotions Formalism.MainNotions Filter Topology Polynomial
variable {D : D7} {Dall Dgood : ℕ}
variable (D)

theorem Formalism.MainNotions.ArithmeticCylinders.labelCountSpace_toAt_of_labelCountGoodInjective {D : D7} (A : AllRows D) (h : LabelCountGoodInjective A) : LabelCountSpace A.toAt := by sorry
