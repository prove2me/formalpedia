-- Prove2me | Theorems.hex_48.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_bergmanDens_symm_f106e3d8ad72
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_bergmanDens_symm_f106e3d8ad72
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:16:17.802918+00:00
-- url     : https://prove2.me/theorems/48e6754d-b99e-5890-97ee-1af8f52e78bd
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum bergman Dens symm f106e3d8ad72: P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum bergman Dens symm f1
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum bergman Dens symm f106e3d8ad72 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum bergman Dens symm f106e3d8ad72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanDensChartSum.lean#L315-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanDensChartSum.lean#L315-L324

import Mathlib
import Definitions.hex_9f.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensChartSum
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_c9.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanDensChartSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.A
open scoped ENNReal ContDiff ComplexConjugate Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensChartSum
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
variable [MeasurableSpace X] [BorelSpace X]
variable {L : HolLineBundle A}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_bergmanDens_symm_f106e3d8ad72 (W : Weight L) (dV : SmoothVolume A) (j : Fin A.n) {y : Fin D → ℂ}
    (hy : y ∈ (A.chart j).target) :
    bergmanDens W dV ((A.chart j).symm y) =
      chernTopDens W j y / ((D.factorial : ℝ) * dV.dens j y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BergmanDensChartSum».«bergmanDens_symm» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_bergmanDens_symm_f106e3d8ad72
