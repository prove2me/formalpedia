-- Prove2me | Theorems.hex_ca.hex_b1.Thm_Formalism_MainNotions_CrystallineLiftingInputs_OL_OL_complete_max
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.OL.OL_complete_max
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:47:27.389291+00:00
-- url     : https://prove2.me/theorems/cab16bc7-e9ce-4fa1-8ace-f594f518a76a
-- title:
--   OL: OL complete max
-- statement:
--   The OL construction uses the OL complete max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CompleteOfPow.lean#L51-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CompleteOfPow.lean#L51-L66

import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
import Theorems.hex_78.hex_e9.Thm_Formalism_MainNotions_LiftingTheory_lkd_local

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

theorem Formalism.MainNotions.CrystallineLiftingInputs.OL.OL_complete_max (P : LocPrime l) (LL : FinExt l) :
    letI := Formalism.MainNotions.LiftingTheory.lkd_local P LL
    IsAdicComplete (maximalIdeal ↥(OL LL)) ↥(OL LL) := by sorry
