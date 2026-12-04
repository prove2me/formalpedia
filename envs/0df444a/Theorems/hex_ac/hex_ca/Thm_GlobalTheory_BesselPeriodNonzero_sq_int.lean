-- Prove2me | Theorems.hex_ac.hex_ca.Thm_GlobalTheory_BesselPeriodNonzero_sq_int
-- name    : GlobalTheory.BesselPeriodNonzero.sq_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:24:07.052261+00:00
-- url     : https://prove2.me/theorems/acca6fb1-61ec-55c8-af09-c93724c12be7
-- title:
--   Bessel Period Nonzero: sq int
-- statement:
--   The Bessel Period Nonzero construction uses the sq int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiscreteSeriesBesselGap.lean#L27-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiscreteSeriesBesselGap.lean#L27-L41

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_3c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselQuotientMassEqConstMulNormSqTranslatesStatement
import Definitions.hex_2e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsKFinNeZeroOfCwCont
import Definitions.hex_02.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapDimensionFormula
import Definitions.hex_d3.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumNonneg
import Definitions.hex_1b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrechetContinuousContinuousOnOrbitHasDerivAt
import Definitions.hex_f3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GrowthUnitaryGroupRpowNegIntegrable
import Definitions.hex_e5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DecayThresholdsOfSpectralGapCondition
import Definitions.hex_1f.hex_41.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DecSmoothAtGapOfDecSmooth
import Definitions.hex_2b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesBesselGap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.BesselPeriodNonzero
open Formalism.FourierDecayAlt.P.MatrixMultiplicationContinuity
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal

theorem GlobalTheory.BesselPeriodNonzero.sq_int {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    {ν : Measure X} {f : X → E} {a : ℝ}
    (hf : AEStronglyMeasurable f ν) (ha : 0 ≤ a) (h : ∫⁻ x, (‖f x‖₊ : ℝ≥0∞) ^ 2 ∂ν = ENNReal.ofReal a) :
    Integrable (fun x => ‖f x‖ ^ 2) ν ∧ ∫ x, ‖f x‖ ^ 2 ∂ν = a := by sorry
