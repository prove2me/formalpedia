-- Prove2me | Theorems.hex_68.hex_62.Thm_Formalism_MainNotions_DeltaInvariantLattices_used_conclusion_of_used_inputs
-- name    : Formalism.MainNotions.DeltaInvariantLattices.used_conclusion_of_used_inputs
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:44:47.681549+00:00
-- url     : https://prove2.me/theorems/6862f16c-65a6-4487-8084-44802e4e32de
-- title:
--   Delta Invariant Lattices: used conclusion of used inputs
-- statement:
--   The Delta Invariant Lattices construction uses the used conclusion of used inputs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UsedConclusionOfUsedInputs.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UsedConclusionOfUsedInputs.lean#L20-L22

import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_2c.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedConclusionOfUsedInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DeltaInvariantLattices
open Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem Formalism.MainNotions.DeltaInvariantLattices.used_conclusion_of_used_inputs {D : Formalism.BasicNotions.D7} {HW : HWOf D.loc} {F : FonOf D.loc D.locA HW}
    {C : CmpOf D.loc D.locA HW F} (h : DeltaInvariantNormBound D HW F C) : UsedLocalConclusion D HW F C := by sorry
