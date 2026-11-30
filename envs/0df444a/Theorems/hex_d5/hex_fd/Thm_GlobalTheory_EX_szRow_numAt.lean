-- Prove2me | Theorems.hex_d5.hex_fd.Thm_GlobalTheory_EX_szRow_numAt
-- name    : GlobalTheory.EX.szRow_numAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:10:09.670865+00:00
-- url     : https://prove2.me/theorems/d5fd1eb6-7c3c-5676-bae4-d7bb8d4d3335
-- title:
--   EX: sz Row num At
-- statement:
--   The EX construction uses the sz Row num At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowNumAt.lean#L14-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowNumAt.lean#L14-L47

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_6d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitConstantsParameterConditionsLarge
import Definitions.hex_02.hex_38.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowNodeGapBlockLength
import Definitions.hex_07.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowElevenLeSplitBound
import Definitions.hex_d5.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowAndImp
import Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BandWidthLeInvSqOfRankBounds
import Definitions.hex_76.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowNumAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX

theorem GlobalTheory.EX.szRow_numAt :
    SzRow (fun C D L => HostArith D.host → Nonempty (NumAt C L) ∧ ChTT_at L ∧ ChCode_at L 3 C.P.CF) := by sorry
