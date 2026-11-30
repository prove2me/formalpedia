-- Prove2me | Theorems.hex_87.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_locDens_expand_08ff4dd68fa5
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_locDens_expand_08ff4dd68fa5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:10:36.52644+00:00
-- url     : https://prove2.me/theorems/877bcabf-b05d-5da2-a5eb-69653b70b508
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit loc Dens expand 08ff4dd68fa5: P2 M Ground Theory Heights  Heights Analytic Limit loc Dens expand 08ff4dd68fa5
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit loc Dens expand 08ff4dd68fa5 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit loc Dens expand 08ff4dd68fa5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PPolynomialInWeights.lean#L19-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PPolynomialInWeights.lean#L19-L42

import Mathlib
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_31.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PPolynomialInWeights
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
open MeasureTheory
open ReciprocityTheory.AnForm (hessC maDens mdisc)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt ChartPartition locDens integralWith
  MIntegrable)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_locDens_expand_08ff4dd68fa5 (A : FinHolAtlas D X) (Φ : Fin D → LocPot X) (B : Fin D → ι → LocPot X)
    (hB : ∀ k o, IsPotential A (B k o)) (x : ι → ℝ)
    (hΦ : ∀ k b z, (Φ k).φ b z = ∑ o, x o * (B k o).φ b z) (j : Fin A.n) {y : Fin D → ℂ}
    (hy : y ∈ (A.chart j).target) :
    locDens A Φ j y = ∑ σ : Fin D → ι, (∏ k, x (σ k)) * locDens A (fun k => B k (σ k)) j y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«locDens_expand» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_locDens_expand_08ff4dd68fa5
