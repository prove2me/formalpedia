-- Prove2me | Theorems.hex_ce.hex_5d.Thm_GlobalTheory_Amp_SchurBound_smooth_smul
-- name    : GlobalTheory.Amp.SchurBound.smooth_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:58:12.785184+00:00
-- url     : https://prove2.me/theorems/ce5d4600-d7ca-5076-9e78-fe76e411e65b
-- title:
--   Schur Bound: smooth smul
-- statement:
--   The Schur Bound construction uses the smooth smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableBcWeight.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableBcWeight.lean#L44-L50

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
import Theorems.hex_a9.hex_1b.Thm_Formalism_FourierDecayAlt_P_DDSmoothness_smooth_smul
import Theorems.hex_87.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_smooth_smul
import Theorems.hex_02.hex_72.Thm_Formalism_FourierDecayAlt_P_TranslationBesselVanishing_smooth_smul
import Theorems.hex_d1.hex_51.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_smooth_smul
import Theorems.hex_7f.hex_06.Thm_GlobalTheory_SgInf_BesselExt_smooth_smul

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
open scoped Matrix.Norms.Elementwise

theorem GlobalTheory.Amp.SchurBound.smooth_smul {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Mat k r → (H →L[ℂ] H)) (a : ℂ) (v : H) (h : IsSmoothVec (k := k) (r := r) σ v) :
    IsSmoothVec (k := k) (r := r) σ (a • v) := by sorry
