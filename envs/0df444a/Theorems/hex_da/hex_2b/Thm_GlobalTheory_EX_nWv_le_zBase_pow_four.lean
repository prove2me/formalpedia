-- Prove2me | Theorems.hex_da.hex_2b.Thm_GlobalTheory_EX_nWv_le_zBase_pow_four
-- name    : GlobalTheory.EX.nWv_le_zBase_pow_four
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:58:27.659232+00:00
-- url     : https://prove2.me/theorems/da2bf7fa-1deb-5179-9dfe-7fe1af3d3bc4
-- title:
--   EX: n Wv le z Base pow four
-- statement:
--   The EX construction uses the n Wv le z Base pow four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitChoiceWindowRankLePolyBound.lean#L8-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitChoiceWindowRankLePolyBound.lean#L8-L58

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoiceWindowRankLePolyBound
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

theorem GlobalTheory.EX.nWv_le_zBase_pow_four {D : D7} (L : SizeData₂ D) :
    1 ≤ zBase L ∧ (D.R.f : ℝ) * D.R.m ≤ zBase L ∧ ((nWv D.R L.sc : ℕ) : ℝ) ≤ 28 * zBase L ^ 4 := by sorry
