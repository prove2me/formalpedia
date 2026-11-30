-- Prove2me | Theorems.hex_74.hex_4c.Thm_Formalism_MainNotions_N_theorem_one_of_local_package
-- name    : Formalism.MainNotions.N.theorem_one_of_local_package
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:13:21.107442+00:00
-- url     : https://prove2.me/theorems/744c3306-4481-476d-afea-0a0271306a6a
-- title:
--   N: theorem one of local package
-- statement:
--   The N construction uses the theorem one of local package property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/WachRestrictionOfLiftingPackage.lean#L10-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/WachRestrictionOfLiftingPackage.lean#L10-L10

import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_a3.hex_22.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_WachRestrictionOfLiftingPackage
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
open Formalism.BasicNotions

theorem Formalism.MainNotions.N.theorem_one_of_local_package (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (h : Formalism.MainNotions.DeltaInvariantLattices.aux₃ D HW F Cm) : Formalism.MainNotions.DeltaInvariantLattices.wachTheoremLocal D.loc HW D.locA F Cm := by sorry
