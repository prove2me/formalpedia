-- Prove2me | Theorems.hex_62.hex_97.Thm_GlobalTheory_CompanionTheory_SW_Core_PiScale_pi_image_mul
-- name    : GlobalTheory.CompanionTheory.SW.Core.PiScale.pi_image_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:11:17.010802+00:00
-- url     : https://prove2.me/theorems/6297a110-bf5c-5ae2-b4db-738a77eb7bf9
-- title:
--   Pi Scale: pi image mul
-- statement:
--   The Pi Scale construction uses the pi image mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/AdelicHaarMeasureLinearChange.lean#L30-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/AdelicHaarMeasureLinearChange.lean#L30-L77

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_0f.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureScalingStatement
import Definitions.hex_31.hex_f0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureLinearChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.PiScale
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [MeasurableSpace R]
  [BorelSpace R] [SecondCountableTopology R] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.SW.Core.PiScale.pi_image_mul (lf : Measure R) [SigmaFinite lf] (u v : ι → R) (huv : ∀ i, u i * v i = 1)
    (c : ι → ℝ≥0)
    (hc : ∀ i (s : Set R), MeasurableSet s → lf ((fun x => u i * x) '' s) = (c i : ℝ≥0∞) * lf s)
    (s : Set (ι → R)) (hs : MeasurableSet s) :
    (Measure.pi fun _ : ι => lf) ((fun x i => u i * x i) '' s) =
      (∏ i, (c i : ℝ≥0∞)) * (Measure.pi fun _ : ι => lf) s := by sorry
