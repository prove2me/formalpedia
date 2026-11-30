-- Prove2me | Theorems.hex_6b.hex_68.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensIntegrable_chernTopDens_trans_cc786d7cfe1d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensIntegrable_chernTopDens_trans_cc786d7cfe1d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:17:40.983704+00:00
-- url     : https://prove2.me/theorems/6b685859-57d3-59fc-8e92-f33bfefbe86e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Integrable chern Top Dens trans cc786d7cfe1d: P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Integrable chern Top Dens
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Integrable chern Top Dens trans cc786d7cfe1d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Integrable chern Top Dens trans cc786d7cfe1d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanDensIntegrable.lean#L71-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanDensIntegrable.lean#L71-L88

import Mathlib
import Definitions.hex_da.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensIntegrable
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_60.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanDensIntegrable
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensIntegrable
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensIntegrable_chernTopDens_trans_cc786d7cfe1d {L : HolLineBundle A} (W : Weight L) (j k : Fin A.n) {y : Fin D → ℂ}
    (hy : y ∈ ((A.chart j).symm.trans (A.chart k)).source) :
    chernTopDens W j y = Complex.normSq (jacC ((A.chart j).symm.trans (A.chart k)) y).det *
      chernTopDens W k (((A.chart j).symm.trans (A.chart k)) y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BergmanDensIntegrable».«chernTopDens_trans» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensIntegrable_chernTopDens_trans_cc786d7cfe1d
