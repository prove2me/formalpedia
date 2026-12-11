-- Prove2me | Theorems.hex_ba.hex_ce.Thm_GlobalTheory_T_highest_weight_base_change
-- name    : GlobalTheory.T.highest_weight_base_change
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T13:51:11.091904+00:00
-- url     : https://prove2.me/theorems/bace22f2-54a2-59ef-a3b1-18f40b0c114c
-- title:
--   T: highest weight base change
-- statement:
--   The T construction uses the highest weight base change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightBaseChangeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightBaseChangeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_07.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBaseChange
import Mathlib
import Definitions.hex_76.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChange
import Definitions.hex_f1.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjectorStatement
import Definitions.hex_1f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBaseChangeStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.highest_weight_base_change : GlobalTheory.HighWt.BaseChange := by sorry
