-- Prove2me | Theorems.hex_8d.hex_f0.Thm_GlobalTheory_Amp_SchurBound_lintegral_cell
-- name    : GlobalTheory.Amp.SchurBound.lintegral_cell
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:58:19.406301+00:00
-- url     : https://prove2.me/theorems/8df0297d-41ac-5107-ae84-8a8a1c4157fe
-- title:
--   Schur Bound: lintegral cell
-- statement:
--   The Schur Bound construction uses the lintegral cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableBcWeight.lean#L59-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableBcWeight.lean#L59-L96

import Mathlib
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_bd.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_MaximalCompactIsCompact
import Definitions.hex_cf.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHaarOnBesselSubgroupProdMapStatement
import Definitions.hex_13.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentityStatement
import Definitions.hex_c7.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralHilbertSchmidtNormSqBesselAmplitudeLeStatement
import Definitions.hex_b9.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelSchurOfFormalDegreeDensityStatement
import Definitions.hex_ad.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselDoubleCosetMeasureBigCellEqStatement
import Definitions.hex_41.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableHsNormSqAmplitudeBesselUnitaryStatement
import Definitions.hex_e7.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalDataBothAmplitudeSidesStatement
import Definitions.hex_96.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeSizeConsequencesOfWordIndependentHypsStatement
import Definitions.hex_fa.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableBcWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.SchurBound

theorem GlobalTheory.Amp.SchurBound.lintegral_cell {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (w : X → ℝ)
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (φ : X → Y) (S : Set Y) (F : Y → ℝ) (a : ℝ) (ha : 0 < a)
    (hφ : AEMeasurable φ (μ.withDensity fun x => ENNReal.ofReal (w x)))
    (hS : (ENNReal.ofReal a • (μ.withDensity fun x => ENNReal.ofReal (w x)).map φ) Sᶜ = 0)
    (hF : Measurable (S.indicator F)) :
    ∫⁻ y, ENNReal.ofReal (F y) ∂(ENNReal.ofReal a • (μ.withDensity fun x => ENNReal.ofReal (w x)).map φ) =
      ENNReal.ofReal a * ∫⁻ x, ENNReal.ofReal (w x * F (φ x)) ∂μ := by sorry
