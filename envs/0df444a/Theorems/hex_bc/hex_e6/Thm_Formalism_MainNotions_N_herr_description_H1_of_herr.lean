-- Prove2me | Theorems.hex_bc.hex_e6.Thm_Formalism_MainNotions_N_herr_description_H1_of_herr
-- name    : Formalism.MainNotions.N.herr_description_H1_of_herr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:28:54.993064+00:00
-- url     : https://prove2.me/theorems/bce6b46d-03cb-4d20-b70c-3c59a5aae1d7
-- title:
--   N: herr description H1 of herr
-- statement:
--   The N construction uses the herr description H1 of herr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/HerrDescriptionH1OfHerr.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/HerrDescriptionH1OfHerr.lean#L12-L16

import Definitions.hex_a3.hex_22.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_WachRestrictionOfLiftingPackage
import Definitions.hex_0e.hex_9f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ClassMapInjectiveBijectiveNorms
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_ed.hex_3b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_HerrDescriptionH1OfHerr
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

theorem Formalism.MainNotions.N.herr_description_H1_of_herr (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (h : Formalism.MainNotions.LocalSituation.ClassMapInjectiveBijectiveNorms D HW F) : Formalism.MainNotions.DeltaInvariantLattices.adm2 D HW F := by sorry
