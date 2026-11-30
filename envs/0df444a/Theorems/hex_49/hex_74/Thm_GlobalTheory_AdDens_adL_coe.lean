-- Prove2me | Theorems.hex_49.hex_74.Thm_GlobalTheory_AdDens_adL_coe
-- name    : GlobalTheory.AdDens.adL_coe
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:17:52.322277+00:00
-- url     : https://prove2.me/theorems/49746522-503b-45ac-94d1-a1d882185dc7
-- title:
--   Ad Dens: ad L coe
-- statement:
--   The Ad Dens construction uses the ad L coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarDensityConjUnitaryHermitianGroups.lean#L207-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarDensityConjUnitaryHermitianGroups.lean#L207-L208

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_fb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedMatrixSubgroupTheoremStatement
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChartStatement
import Definitions.hex_f3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarDensityConjUnitaryHermitianGroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.AdDens

theorem GlobalTheory.AdDens.adL_coe {m : ℕ} {H H' A B : Matrix (Fin m) (Fin m) ℂ} (hAB : A * B = 1) (h : Bᴴ * H' * B = H)
    (h' : Aᴴ * H * A = H') (x : lieE (UH H)) : (adL hAB h h' x : EE m) = cj B A x := by sorry
