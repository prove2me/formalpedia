-- Prove2me | Theorems.hex_5d.hex_c5.Thm_Formalism_MainNotions_UnusedSlot80_gamma_uniformizer_divisible_statement
-- name    : Formalism.MainNotions.UnusedSlot80.gamma_uniformizer_divisible_statement
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:19:06.346129+00:00
-- url     : https://prove2.me/theorems/5dc55516-ec00-5744-9408-818af71192ad
-- title:
--   Unused Slot80: gamma uniformizer divisible statement
-- statement:
--   The Unused Slot80 construction uses the gamma uniformizer divisible statement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorGeneralOfRingCondition.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorGeneralOfRingCondition.lean#L88-L91

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_7c.hex_12.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerSecondTheoremHolds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem Formalism.MainNotions.UnusedSlot80.gamma_uniformizer_divisible_statement (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) : UniformiserGammaTheorem D HW F := by sorry
