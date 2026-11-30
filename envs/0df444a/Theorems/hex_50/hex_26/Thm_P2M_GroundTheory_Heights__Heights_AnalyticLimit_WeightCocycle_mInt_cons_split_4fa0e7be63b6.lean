-- Prove2me | Theorems.hex_50.hex_26.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_mInt_cons_split_4fa0e7be63b6
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_mInt_cons_split_4fa0e7be63b6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:09:38.93189+00:00
-- url     : https://prove2.me/theorems/5026bdcf-3f96-5faf-99c8-468d949a23bf
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle m Int cons split 4fa0e7be63b6: P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle m Int cons split 4fa0e7be63b6
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle m Int cons split 4fa0e7be63b6 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle m Int cons split 4fa0e7be63b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L102-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L102-L129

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_mInt_cons_split_4fa0e7be63b6 {e : ℕ} (A : FinHolAtlas (e + 1) X) {a q : LocPot X} {v : X → ℝ}
    (ha : IsPotential A a) (hv : A.Smooth v) (hqv : ∀ z y, q.φ z y = a.φ z y + v y)
    (L : List (LocPot X)) (hL : ∀ x ∈ L, IsPotential A x) (g : X → ℝ) (hg : Continuous g) :
    mInt A (tupleOfList (e + 1) (q :: L)) g =
      mInt A (tupleOfList (e + 1) (a :: L)) g + mInt A (tupleOfList (e + 1) (LocPot.ofFun v :: L)) g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«WeightCocycle».«mInt_cons_split» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_mInt_cons_split_4fa0e7be63b6
