-- Prove2me | Theorems.hex_5d.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_tele_d0adaba38ddc
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_tele_d0adaba38ddc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:09:36.569474+00:00
-- url     : https://prove2.me/theorems/5d0bf97e-e6ad-5054-99c4-ae99d7aa25e7
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle tele d0adaba38ddc: P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle tele d0adaba38ddc
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle tele d0adaba38ddc construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle tele d0adaba38ddc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L131-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L131-L177

import Mathlib
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_de.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PWeightCocycle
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
open MeasureTheory Finset
open ReciprocityTheory.AnForm.M
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
variable {X : Type} [TopologicalSpace X]
variable [CompactSpace X] [T2Space X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_tele_d0adaba38ddc {e : ℕ} (A : FinHolAtlas (e + 1) X) {a q : LocPot X} {v : X → ℝ}
    (ha : IsPotential A a) (hq : IsPotential A q) (hv : A.Smooth v)
    (hqv : ∀ z y, q.φ z y = a.φ z y + v y) (P : List (LocPot X)) (hP : ∀ x ∈ P, IsPotential A x)
    (m : ℕ) (hm : P.length + m = e + 1) (g : X → ℝ) (hg : Continuous g) :
    mInt A (tupleOfList (e + 1) (P ++ List.replicate m q)) g =
      mInt A (tupleOfList (e + 1) (P ++ List.replicate m a)) g +
        ∑ j ∈ range m, mInt A (tupleOfList (e + 1)
          (LocPot.ofFun v :: (P ++ List.replicate j q ++ List.replicate (m - 1 - j) a))) g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«WeightCocycle».«tele» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_tele_d0adaba38ddc
