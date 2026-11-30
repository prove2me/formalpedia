-- Prove2me | Theorems.hex_98.hex_6d.Thm_GlobalTheory_GaussMean_RealDensityCc_density_eq_prod_of_isDens
-- name    : GlobalTheory.GaussMean.RealDensityCc.density_eq_prod_of_isDens
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:04:44.376141+00:00
-- url     : https://prove2.me/theorems/986dd4ce-24f0-57e8-a5e5-d490b4268567
-- title:
--   Real Density Cc: density eq prod of is Dens
-- statement:
--   The Real Density Cc construction uses the density eq prod of is Dens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ArchimedeanDensityProductTestFunctionAtSign.lean#L92-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ArchimedeanDensityProductTestFunctionAtSign.lean#L92-L120

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualMeasureGaussian
import Definitions.hex_07.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualMeasureRealDiagonal
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ComplexCoordinatesMeasurePreserving
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
import Definitions.hex_97.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ArchimedeanDensityProductTestFunctionAtSign
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.RealDensityCc
open GlobalTheory.GaussMean.RealDensity GlobalTheory.GaussMean.Density Filter Topology

theorem GlobalTheory.GaussMean.RealDensityCc.density_eq_prod_of_isDens (ι : Type) [Fintype ι] (n : ℕ) (ε : ι → Fin n → Bool)
    (φ : ι → (Fin n → ℂ) → ℝ) (D : ι → ℝ → ℝ) (hD : ∀ v, IsDens (ε v) (φ v) (D v)) (G : (ι → ℝ) → ℂ)
    (hG : ContinuousOn G {b | ∀ v, b v ≠ 0})
    (h : ∀ S : Set (ι → ℝ), IsCompact S → S ⊆ {b | ∀ v, b v ≠ 0} →
      ∫ y in (fun (y : ι → Fin n → ℂ) (v : ι) => qEps (ε v) (y v)) ⁻¹' S, ((∏ v, φ v (y v) : ℝ) : ℂ) =
        ∫ b in S, G b)
    (b : ι → ℝ) (hb : ∀ v, b v ≠ 0) : G b = ((∏ v, D v (b v) : ℝ) : ℂ) := by sorry
