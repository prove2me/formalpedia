-- Prove2me | Theorems.hex_8c.hex_20.Thm_GlobalTheory_Deep_farModerate_of_farBound
-- name    : GlobalTheory.Deep.farModerate_of_farBound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:44:48.983452+00:00
-- url     : https://prove2.me/theorems/8c20d5f6-a333-5475-890d-850a715b9036
-- title:
--   Deep: far Moderate of far Bound
-- statement:
--   The Deep construction uses the far Moderate of far Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FarTermsModerateRegionOfFlagBound.lean#L53-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FarTermsModerateRegionOfFlagBound.lean#L53-L113

import Mathlib
import Definitions.hex_2e.hex_c4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_CuspFrame
import Definitions.hex_6c.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_FarTermSum
import Definitions.hex_ce.hex_ec.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_FarTermsLatticeBound
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_dd.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountHypPAtAddQAt
import Definitions.hex_ce.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GapThresholdPaysFarTerms
import Definitions.hex_1c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FarTermsModerateRegionOfFlagBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.Deep

theorem GlobalTheory.Deep.farModerate_of_farBound :
    GlobalTheory.FlagMeas.FlagMeasureBound → GlobalTheory.Deep.FarBound → GlobalTheory.IndefiniteRowSideFullHecke.FarTermsModerate.FarModerate := by sorry
