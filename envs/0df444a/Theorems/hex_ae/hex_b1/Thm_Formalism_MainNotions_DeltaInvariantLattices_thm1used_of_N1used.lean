-- Prove2me | Theorems.hex_ae.hex_b1.Thm_Formalism_MainNotions_DeltaInvariantLattices_thm1used_of_N1used
-- name    : Formalism.MainNotions.DeltaInvariantLattices.thm1used_of_N1used
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:24:00.502851+00:00
-- url     : https://prove2.me/theorems/aeb1de74-75cd-5fb6-8e9d-db01fdfdd5df
-- title:
--   Delta Invariant Lattices: thm1used of N1used
-- statement:
--   The Delta Invariant Lattices construction uses the thm1used of N1used property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UsedConclusionOfUsedInputs.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UsedConclusionOfUsedInputs.lean#L9-L13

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

theorem Formalism.MainNotions.DeltaInvariantLattices.thm1used_of_N1used {D : Formalism.BasicNotions.D7} {HW : HWOf D.loc} {F : FonOf D.loc D.locA HW}
    {C : CmpOf D.loc D.locA HW F} (h : DeltaInvariantNormBound D HW F C) : deltaInvariantLatticeGlobal D HW F C := by sorry
