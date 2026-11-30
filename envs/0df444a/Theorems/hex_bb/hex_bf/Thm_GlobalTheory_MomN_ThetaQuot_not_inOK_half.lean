-- Prove2me | Theorems.hex_bb.hex_bf.Thm_GlobalTheory_MomN_ThetaQuot_not_inOK_half
-- name    : GlobalTheory.MomN.ThetaQuot.not_inOK_half
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:52:42.756382+00:00
-- url     : https://prove2.me/theorems/bbbff2f8-60fe-5706-86ba-d38aae0780d3
-- title:
--   Theta Quot: not in OK half
-- statement:
--   The Theta Quot construction uses the not in OK half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CpSeriesBoundedThetaLevelValueOne.lean#L28-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CpSeriesBoundedThetaLevelValueOne.lean#L28-L37

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_63.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffBoundedTaylorEllipticOfPoles
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_56.hex_07.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmEvenThetaSeriesChartCoeffIntegral
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Definitions.hex_b5.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CpSeriesBoundedThetaLevelValueOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate Topology
open GlobalTheory GlobalTheory.MomN GlobalTheory.MomN.ThetaQuot
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomN.ThetaQuot.not_inOK_half {d : ℕ} (hd : 0 < d) : ¬ InOK d (1 / 2) := by sorry
