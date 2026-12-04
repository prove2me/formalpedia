-- Prove2me | Theorems.hex_a3.hex_07.Thm_GlobalTheory_BesselIsometry_closable
-- name    : GlobalTheory.BesselIsometry.closable
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:00:57.124681+00:00
-- url     : https://prove2.me/theorems/a3076cf1-09a5-51eb-94e3-ef84f56fadd5
-- title:
--   Bessel Isometry: closable
-- statement:
--   The Bessel Isometry construction uses the closable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselQuotientMassEqConstMulNormSqTranslates.lean#L88-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselQuotientMassEqConstMulNormSqTranslates.lean#L88-L211

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_f3.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SobolevContinuousFormGardingVector
import Definitions.hex_50.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorWordActionContinuous
import Definitions.hex_12.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerOfNormEq
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_04.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HcTypeWContinuousUnitaryIrreducible
import Definitions.hex_4a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivedActionDiscreteSeriesProperties
import Definitions.hex_1b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrechetContinuousContinuousOnOrbitHasDerivAt
import Definitions.hex_e5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureRightInvariant
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitaryGroupMatGroupUnimodularStatement
import Definitions.hex_b8.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSubgroupProductMeasureIsHaarStatement
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
import Definitions.hex_00.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselQuotientMassEqConstMulNormSqTranslates
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BesselIsometry
open Formalism.MainNotions.S GlobalTheory.SmVec MeasureTheory Matrix Filter
open scoped InnerProductSpace Topology ENNReal
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {X V : Type} [MeasurableSpace X] {ν : Measure X} [SigmaFinite ν]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem GlobalTheory.BesselIsometry.closable (hσ : IsURepOn (UJset ε) σ) (D : Submodule ℂ H) (a : H →ₗ[ℂ] (X → V)) (A : H →ₗ[ℂ] Lp V 2 ν)
    (hD : ∀ g : Formalism.REAL.UJ ε, ∀ v ∈ D, σ (umat g) v ∈ D) (hA : ∀ v ∈ D, (A v : X → V) =ᵐ[ν] a v)
    (hn : ∀ g : Formalism.REAL.UJ ε, ∀ v ∈ D, ‖A (σ (umat g) v)‖ = ‖A v‖)
    (hm : ∀ v ∈ D, AEStronglyMeasurable (fun p : Formalism.REAL.UJ ε × X => a (σ (umat p.1) v) p.2)
      ((Formalism.REAL.muG ε).prod ν))
    (hp : ∀ᵐ x ∂ν, (∀ v ∈ D, Continuous fun g : Formalism.REAL.UJ ε => a (σ (umat g) v) x) ∧
      ∀ (ξ : V) φ, IsTest φ → (∃ C : ℝ, ∀ w, ‖⟪ξ, a (gard ε σ φ w) x⟫_ℂ‖ ≤ C * ‖w‖) ∧
        ∀ v ∈ D, ⟪ξ, a (gard ε σ φ v) x⟫_ℂ =
          ∫ g : Formalism.REAL.UJ ε, φ (umat g) • ⟪ξ, a (σ (umat g) v) x⟫_ℂ ∂(Formalism.REAL.muG ε))
    (u : ℕ → H) (f : Lp V 2 ν) (hu : ∀ i, u i ∈ D) (hu0 : Tendsto u atTop (𝓝 0))
    (hf : Tendsto (fun i => A (u i)) atTop (𝓝 f)) : f = 0 := by sorry
