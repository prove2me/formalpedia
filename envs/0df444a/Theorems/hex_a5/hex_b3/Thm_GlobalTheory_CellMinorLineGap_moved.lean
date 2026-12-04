-- Prove2me | Theorems.hex_a5.hex_b3.Thm_GlobalTheory_CellMinorLineGap_moved
-- name    : GlobalTheory.CellMinorLineGap.moved
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:52:27.791657+00:00
-- url     : https://prove2.me/theorems/a5b35ad1-3a22-536f-8a67-a52b350d404c
-- title:
--   Cell Minor Line Gap: moved
-- statement:
--   The Cell Minor Line Gap construction uses the moved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LeadingMinorLineUnitAmplitudesLargeGaps.lean#L216-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LeadingMinorLineUnitAmplitudesLargeGaps.lean#L216-L232

import Mathlib
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_68.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstNormAddSubsetIndicatorLe
import Definitions.hex_d5.hex_88.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorMomentEstimateStatement
import Definitions.hex_b0.hex_4a.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FamilySetupBesselGrowthStatement
import Definitions.hex_a8.hex_74.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_HaarEqSmul
import Definitions.hex_f6.hex_b1.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_PieriTensorDecompositionStatement
import Definitions.hex_fc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeEqSmulNormalisedAmplitudeLargeGapStatement
import Definitions.hex_80.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalizedBesselMapsAnyScalePieriConstants
import Definitions.hex_0f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudePieriRelevantCellLargeGapStatement
import Definitions.hex_a6.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DatumDegreeEqMulFormalDegreeGap
import Definitions.hex_76.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGoodLocalDatumOfNonzeroPeriodsGapStatement
import Definitions.hex_fa.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeLocalDataMomentPieriHypothesesStatement
import Definitions.hex_e8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselExteriorPowerConstantBoundLargeGapStatement
import Definitions.hex_16.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamiliesHaveLargeGapOfNumericalHypothesesStatement
import Definitions.hex_e7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OpenCellAmplitudeNormEqConstDivDegreeLargeGapStatement
import Definitions.hex_3d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrivialWedgeDecompositionDiscreteSeriesLargeGapsStatement
import Definitions.hex_d9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeadingMinorLineUnitAmplitudesLargeGaps
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_20.hex_72.Thm_GlobalTheory_CellMinorLine_moved
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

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
open GlobalTheory GlobalTheory.CellMinorLineGap
open GlobalTheory.CellMinorLine GlobalTheory.BesselMove
variable {k r q0 : ℕ}
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [FiniteDimensional ℂ Wp]
  {z : Fin (2 * r + k + 1) → ℂ} {π : MM k r → (Wp →L[ℂ] Wp)} {μW μN μG νq : Measure (Mt k r)} {t : MM k r}

theorem GlobalTheory.CellMinorLineGap.moved (hH : GlobalTheory.GapIn.Hyp) {u : ℕ → ℝ} {c : ℂ} (ht : t ∈ GG k r)
    (hN : ∀ n, n ∈ Nset k r ↔ t * n * t⁻¹ ∈ Nset k r)
    (hc : ∀ h ∈ UWset k r z, t * h = h * t)
    (hψ : ∀ n ∈ Nset k r, psi k r z cStd n = psi k r z c (t * n * t⁻¹)) (hS : SideG k r z π u μW μN μG νq)
    {R : Rep k r} {ε mu} (hR : R.IsDS ε mu) {l₁ : R.H → Wp}
    (hl : IsBeL R z π μW (μN.map fun x => fun i j => (t⁻¹ * Matrix.of x * t) i j) l₁) :
    PI.BesselMapUniq.IsBesselMapSm (k := k) (r := r) z (psi k r z c) R.σ π (fun v => l₁ (R.σ t⁻¹ v)) ∧
    ∀ x ∈ R.sm, ∀ v ∈ R.TK, Formalism.FourierDecayAlt.ThreeDimData.be z c π R.σ μW μN x v =
      (innerSL ℂ (l₁ (R.σ t⁻¹ v))).smulRight (l₁ (R.σ t⁻¹ x)) := by sorry
