-- Prove2me | Theorems.hex_9b.hex_43.Thm_Formalism_MainNotions_J_family_scale_epsilon_condition
-- name    : Formalism.MainNotions.J.family_scale_epsilon_condition
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:09:08.961024+00:00
-- url     : https://prove2.me/theorems/9b434d07-6239-5b53-bec3-f03874ea5935
-- title:
--   J: family scale epsilon condition
-- statement:
--   The J construction uses the family scale epsilon condition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/NandDIVi.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/NandDIVi.lean#L10-L17

import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ed.hex_3f.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions

theorem Formalism.MainNotions.J.family_scale_epsilon_condition {eps : ℝ} (Fm : FamP eps) (h : Formalism.MainNotions.ArithmeticCylinders.FamilyExpDeficitBound' Fm) : Formalism.MainNotions.LocalQuadraticParts.IrreducibilityFamily Fm := by sorry
