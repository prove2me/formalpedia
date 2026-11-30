-- Prove2me | Theorems.hex_af.hex_cd.Thm_GlobalTheory_T_explicitChoice_windowRank_le_polyBound
-- name    : GlobalTheory.T.explicitChoice_windowRank_le_polyBound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:33:44.938246+00:00
-- url     : https://prove2.me/theorems/afcd4771-1b8a-52b8-a9f3-4d8d19408fd8
-- title:
--   T: explicit Choice window Rank le poly Bound
-- statement:
--   The T construction uses the explicit Choice window Rank le poly Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitChoiceWindowRankLePolyBoundStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitChoiceWindowRankLePolyBoundStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoiceWindowRankLePolyBound
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_48.hex_af.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoiceWindowRankLePolyBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.explicitChoice_windowRank_le_polyBound : SzRow (fun C D L => ((2 * (D.R.f : ℝ) * D.R.m) ^ 4 * ((nWv D.R L.sc : ℕ) : ℝ) ≤ (C.T.CP * zBase L ^ C.T.eP)) ∧ (((nWv D.R L.sc : ℕ) : ℝ) ≤ (C.T.CP * zBase L ^ C.T.eP))) := by sorry
