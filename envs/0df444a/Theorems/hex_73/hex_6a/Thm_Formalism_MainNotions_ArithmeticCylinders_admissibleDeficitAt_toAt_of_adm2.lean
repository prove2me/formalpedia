-- Prove2me | Theorems.hex_73.hex_6a.Thm_Formalism_MainNotions_ArithmeticCylinders_admissibleDeficitAt_toAt_of_adm2
-- name    : Formalism.MainNotions.ArithmeticCylinders.admissibleDeficitAt_toAt_of_adm2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:46:09.985956+00:00
-- url     : https://prove2.me/theorems/736a6589-7825-56b8-9efe-ed6fb6761a0b
-- title:
--   Arithmetic Cylinders: admissible Deficit At to At of adm2
-- statement:
--   The Arithmetic Cylinders construction uses the admissible Deficit At to At of adm2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CylinderCountFamily.lean#L93-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CylinderCountFamily.lean#L93-L94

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

theorem Formalism.MainNotions.ArithmeticCylinders.admissibleDeficitAt_toAt_of_adm2 {D : D7} (A : AllRows D) {n₀ : ℕ} {Alev C₃ c₃ cb CL : ℝ} (h : Adm2 D A n₀ Alev C₃ c₃ cb CL) :
    Adm2At D A.toAt n₀ Alev C₃ c₃ cb CL := by sorry
