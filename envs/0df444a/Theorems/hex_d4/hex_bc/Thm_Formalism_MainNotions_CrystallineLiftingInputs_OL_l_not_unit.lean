-- Prove2me | Theorems.hex_d4.hex_bc.Thm_Formalism_MainNotions_CrystallineLiftingInputs_OL_l_not_unit
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.OL.l_not_unit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:22:16.402589+00:00
-- url     : https://prove2.me/theorems/d4bc34c7-cbef-597d-bd35-164ceb0f00f9
-- title:
--   OL: l not unit
-- statement:
--   The OL construction uses the l not unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CompleteOfPow.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CompleteOfPow.lean#L26-L32

import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.OL
open Formalism.BasicNotions Formalism.BasicNotions.Loc IsLocalRing
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.MainNotions.CrystallineLiftingInputs.OL.l_not_unit (P : LocPrime l) (LL : FinExt l) : ¬ IsUnit ((l : ℕ) : ↥(OL LL)) := by sorry
