-- Prove2me | Theorems.hex_cd.hex_ed.Thm_Formalism_L2_S_Pv_PeriodG_periodContG_at
-- name    : Formalism.L2.S.Pv.PeriodG.periodContG_at
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T17:14:35.9365+00:00
-- url     : https://prove2.me/theorems/cded2675-ba50-5a81-8857-7cfe86830f90
-- title:
--   Period G: period Cont G at
-- statement:
--   The Period G construction uses the period Cont G at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/PeriodG.lean#L97-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/PeriodG.lean#L97-L162

import Definitions.hex_52.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_BesselSplit
import Definitions.hex_d6.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurG
import Definitions.hex_e0.hex_21.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundOfCompact
import Definitions.hex_bf.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_GrowthSphericalBound
import Definitions.hex_4f.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReproducingFormulaReduction
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_53.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PeriodG
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.PeriodG
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.BesselSplit
variable {k r : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [FiniteDimensional ℂ Vp]

theorem Formalism.L2.S.Pv.PeriodG.periodContG_at {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ} {σ : Mat k r → (H →L[ℂ] H)}
    {z : Fin (2 * r + k + 1) → ℂ} (c : Fin r → ℂ) {u : Fin k → ℝ} {π : Mat k r → (Vp →L[ℂ] Vp)}
    {μW μN μG νq : Measure (Mt k r)} {h : ℝ} (m : ℕ)
    (hlam : IsHCParam lam) (hσ : IsDSHpk k r ε lam σ) (hz : inWb k r z) (hT : 0 < Tz k r z)
    (hπ : IsHCTypeW k r z u π) (hW : IsHaarOn (UWset k r z) μW) (hN : IsHaarOn (Nset k r) μN)
    (hG : IsHaarOn (UH (Hpk k r)) μG) (hq : IsQuotMeas μG (muS μW μN) νq)
    (hgap : GapAtLeast ε lam h) (hm : ReciprocityTheory.ChartRestriction.DS.thrStar ε + m < h) (hmA : Formalism.FourierDecayAlt.ThreeDimData.AG k r < m) :
    (∀ v ∈ smoothVecs (k := k) (r := r) σ, ∀ v' ∈ smoothVecs (k := k) (r := r) σ,
      Integrable (beInt σ π (psiGen k r z c) v v') (μW.prod μN)) ∧
    (∀ v' ∈ smoothVecs (k := k) (r := r) σ,
      IsCWCont (k := k) (r := r) σ (fun v => beOp μW μN σ π (psiGen k r z c) v v')) ∧
    (∀ v ∈ smoothVecs (k := k) (r := r) σ,
      IsCWCont (k := k) (r := r) σ (fun v' => beOp μW μN σ π (psiGen k r z c) v v')) := by sorry
