-- Prove2me | Theorems.hex_cf.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_locDens_potForm_congr_04fde857fe53
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_locDens_potForm_congr_04fde857fe53
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:06:54.442798+00:00
-- url     : https://prove2.me/theorems/cf4fed07-c886-4198-a577-127917cf6e7e
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit loc Dens pot Form congr 04fde857fe53: P2 M Ground Theory Heights  Heights Analytic Limit loc Dens pot Form congr 04fde857fe53
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit loc Dens pot Form congr 04fde857fe53 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit loc Dens pot Form congr 04fde857fe53 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/IntegrableOfTendstoOfIntegralLe.lean#L26-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/IntegrableOfTendstoOfIntegralLe.lean#L26-L39

import Mathlib
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_5b.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureB
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_ee.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_IntegrableOfTendstoOfIntegralLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm (hessC)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPsh locDens mInt MIntegrable)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_locDens_potForm_congr_04fde857fe53 (A : FinHolAtlas D X) (th : LocPot X) (u v : Fin D → X → ℝ)
    (W : Set X) (hW : IsOpen W) (j : Fin A.n) {y : Fin D → ℂ} (hy : y ∈ (A.chart j).target)
    (hyW : (A.chart j).symm y ∈ W) (hc : ∀ i, ∃ c : ℝ, ∀ x ∈ W, v i x = u i x + c) :
    locDens A (fun i => potForm th (v i)) j y = locDens A (fun i => potForm th (u i)) j y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«locDens_potForm_congr» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_locDens_potForm_congr_04fde857fe53
