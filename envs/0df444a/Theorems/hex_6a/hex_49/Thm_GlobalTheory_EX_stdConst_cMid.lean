-- Prove2me | Theorems.hex_6a.hex_49.Thm_GlobalTheory_EX_stdConst_cMid
-- name    : GlobalTheory.EX.stdConst_cMid
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:57:42.255798+00:00
-- url     : https://prove2.me/theorems/6a49033a-40e9-58b9-a3b2-550926076031
-- title:
--   EX: std Const c Mid
-- statement:
--   The EX construction uses the std Const c Mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsStdLarge.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsStdLarge.lean#L32-L34

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_b2.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsStdLarge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
noncomputable section
open GlobalTheory GlobalTheory.EX

theorem GlobalTheory.EX.stdConst_cMid (CT2 C8 p m l c : ℝ)
    (h : c ∈ (stdConst CT2 C8 p m l).cMid (stdConst CT2 C8 p m l).P.CF) : c = m := by sorry
