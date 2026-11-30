-- Prove2me | Theorems.hex_7d.hex_57.Thm_P2M_GlobalTheory_MomOne_TransNorm_bd_eval__95e671f3549a
-- name    : P2M_GlobalTheory_MomOne_TransNorm_bd_eval__95e671f3549a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:12:20.474774+00:00
-- url     : https://prove2.me/theorems/7d57984f-2879-5a3f-80d0-a3cf42440603
-- title:
--   P2 M Global Theory Mom One Trans Norm bd eval  95e671f3549a: P2 M Global Theory Mom One Trans Norm bd eval  95e671f3549a
-- statement:
--   The P2 M Global Theory Mom One Trans Norm bd eval  95e671f3549a construction uses the P2 M Global Theory Mom One Trans Norm bd eval  95e671f3549a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpTransportedTaylorSeriesTranslateNormLe.lean#L103-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpTransportedTaylorSeriesTranslateNormLe.lean#L103-L108

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_ed.hex_88.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormLeOfDistinct
import Definitions.hex_c6.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralWeierstrassChartXyUnitSeriesStatement
import Definitions.hex_5f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsEllipticFunctionMulProdEqXyStatement
import Definitions.hex_24.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChartHatCoeffBoundsStatement
import Definitions.hex_86.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesTranslateNormLe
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
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TransNorm
variable {q : ℕ} [Fact q.Prime]

theorem P2M_GlobalTheory_MomOne_TransNorm_bd_eval__95e671f3549a (ι : ℂ ≃+* ℂ_[q]) (p : Polynomial ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ i ≤ p.natDegree, ‖ι (p.coeff i)‖ ≤ B) {f : ℂ_[q]⟦X⟧} (hf : Bd 1 f) :
    Bd B (p.eval₂ ((C : ℂ_[q] →+* ℂ_[q]⟦X⟧).comp (ι : ℂ →+* ℂ_[q])) f) := by sorry

alias «GlobalTheory».«MomOne».«TransNorm».«bd_eval₂» := P2M_GlobalTheory_MomOne_TransNorm_bd_eval__95e671f3549a
