-- Prove2me | Theorems.hex_95.hex_0f.Thm_GlobalTheory_MomOne_MulDegree_BdT_add
-- name    : GlobalTheory.MomOne.MulDegree.BdT.add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:53:13.02946+00:00
-- url     : https://prove2.me/theorems/950f0736-2cb3-5f71-ac28-ab6c48b442c3
-- title:
--   Bd T: add
-- statement:
--   The Bd T construction uses the add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsUnitCoeffMulSeriesLeNorm.lean#L196-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsUnitCoeffMulSeriesLeNorm.lean#L196-L197

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_1f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsNumeratorOfInvolution
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_ed.hex_88.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormLeOfDistinct
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_6e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralWeierstrassChartXyUnitSeries
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Definitions.hex_fb.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUnitCoeffMulSeriesLeNorm
import Theorems.hex_08.hex_f8.Thm_GlobalTheory_MomOne_ChartXY_IntLt_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.MulDegree
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomOne.MulDegree.BdT.add {n : ℕ} {B : ℝ} {f g : ℂ_[q]⟦X⟧} (hf : BdT n B f) (hg : BdT n B g) : BdT n B (f + g) := by sorry
