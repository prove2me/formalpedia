-- Prove2me | Theorems.hex_8f.hex_e2.Thm_GlobalTheory_T_explicitChoice_rowWeight_ratio_and_lastCloud_le_twice_first
-- name    : GlobalTheory.T.explicitChoice_rowWeight_ratio_and_lastCloud_le_twice_first
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:33:42.623506+00:00
-- url     : https://prove2.me/theorems/8fe22d26-dbe4-536a-8192-8df9749e3768
-- title:
--   T: explicit Choice row Weight ratio and last Cloud le twice first
-- statement:
--   The T construction uses the explicit Choice row Weight ratio and last Cloud le twice first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitChoiceRowWeightRatioAndLastCloudLeTwiceFStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitChoiceRowWeightRatioAndLastCloudLeTwiceFStatement.lean#L7-L8

import Mathlib
import Definitions.hex_0b.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoiceRowWeightRatioAndLastCloudLeTwiceF
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_4e.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoiceRowWeightRatioAndLastCloudLeTwiceFStatement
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

theorem GlobalTheory.T.explicitChoice_rowWeight_ratio_and_lastCloud_le_twice_first : SzRow (fun C D L => (∀ j j' τ τ', 1 ≤ j → j ≤ D.R.m → 1 ≤ j' → j' ≤ D.R.m → wj D j τ ≤ L.sc.X'' D.R.n * wj D j' τ') ∧ (∀ τ (hm : 0 < D.R.m), (D.hc τ).b ⟨D.R.m - 1, by omega⟩ ≤ 2 * (D.hc τ).b ⟨0, hm⟩)) := by sorry
