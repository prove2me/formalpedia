-- Prove2me | Theorems.hex_52.hex_7a.Thm_Formalism_MainNotions_N_Ln34_splitR_of_steps
-- name    : Formalism.MainNotions.N.Ln34.splitR_of_steps
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:30:49.417211+00:00
-- url     : https://prove2.me/theorems/527a907f-b17c-55a6-a90f-8b7f2ff632e0
-- title:
--   Ln34: split R of steps
-- statement:
--   The Ln34 construction uses the split R of steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SplitROfSteps.lean#L350-L383
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SplitROfSteps.lean#L350-L383

import Definitions.hex_c4.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_MixedPositionHypothesis
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_b6.hex_2b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplitROfSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
set_option maxHeartbeats 2000000

theorem Formalism.MainNotions.N.Ln34.splitR_of_steps (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (h2 : adm2 D HW F) (h2e : HerrClassMapsLocal D HW F) (hE : extOfR D HW) (hW : wKillR D HW)
    (hK : kerLamR D HW) (hN : ninLamR D HW) (hGr : gradNR D HW) (hF : frobPiNR D HW)
    (hγ : gamPiR D HW) (h1 : oneGenR D HW) : splitR D HW := by sorry
