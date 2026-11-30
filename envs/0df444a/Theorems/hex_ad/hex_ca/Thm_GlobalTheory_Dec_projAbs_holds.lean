-- Prove2me | Theorems.hex_ad.hex_ca.Thm_GlobalTheory_Dec_projAbs_holds
-- name    : GlobalTheory.Dec.projAbs_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:43:53.253537+00:00
-- url     : https://prove2.me/theorems/adca6e88-7db7-5f08-9d26-41726b4f9fe1
-- title:
--   Dec: proj Abs holds
-- statement:
--   The Dec construction uses the proj Abs holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProjAbsHolds.lean#L15-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProjAbsHolds.lean#L15-L89

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_62.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SesqEqZeroOfDiagEqZero
import Definitions.hex_4a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsOpIntIntegrable
import Definitions.hex_5f.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MatrixCoeffIdempotentOfOrthogonality
import Definitions.hex_3c.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegratedOperatorIsStarProjectionAndSandwich
import Definitions.hex_8a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteAndIsInvInvariantOfContinuousIntegrab
import Definitions.hex_de.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometricIntertwinerOfMatrixCoeffEq
import Definitions.hex_17.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProjAbsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Dec

theorem GlobalTheory.Dec.projAbs_holds : ProjAbs := by sorry
