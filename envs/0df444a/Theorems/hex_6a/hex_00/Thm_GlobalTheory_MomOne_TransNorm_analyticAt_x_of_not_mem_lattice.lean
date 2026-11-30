-- Prove2me | Theorems.hex_6a.hex_00.Thm_GlobalTheory_MomOne_TransNorm_analyticAt_x_of_not_mem_lattice
-- name    : GlobalTheory.MomOne.TransNorm.analyticAt_x_of_not_mem_lattice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:36:27.604499+00:00
-- url     : https://prove2.me/theorems/6a00a764-5c2f-5ff1-8872-25ef51857c7d
-- title:
--   Trans Norm: analytic At x of not mem lattice
-- statement:
--   The Trans Norm construction uses the analytic At x of not mem lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpTransportedTaylorSeriesTranslateNormLe.lean#L122-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpTransportedTaylorSeriesTranslateNormLe.lean#L122-L125

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_ed.hex_88.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormLeOfDistinct
import Definitions.hex_c6.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralWeierstrassChartXyUnitSeriesStatement
import Definitions.hex_5f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsEllipticFunctionMulProdEqXyStatement
import Definitions.hex_24.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChartHatCoeffBoundsStatement
import Definitions.hex_86.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesTranslateNormLe
import Theorems.hex_bc.hex_a9.Thm_GlobalTheory_MomOne_UW_analyticAt_x_of_not_mem_lattice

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

theorem GlobalTheory.MomOne.TransNorm.analyticAt_x_of_not_mem_lattice (M : Mdl q) {t : ℂ} (ht : t ∉ M.L.lattice) : AnalyticAt ℂ M.x t := by sorry
