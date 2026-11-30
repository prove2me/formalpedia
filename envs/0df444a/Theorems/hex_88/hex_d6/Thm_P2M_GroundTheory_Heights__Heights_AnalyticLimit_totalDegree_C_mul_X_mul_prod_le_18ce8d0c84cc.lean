-- Prove2me | Theorems.hex_88.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_totalDegree_C_mul_X_mul_prod_le_18ce8d0c84cc
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_totalDegree_C_mul_X_mul_prod_le_18ce8d0c84cc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:12:01.653744+00:00
-- url     : https://prove2.me/theorems/88d67ebc-fa66-4b7c-8000-49c0106a0ebd
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit total Degree C mul X mul prod le 18ce8d0c84cc: P2 M Ground Theory Heights  Heights Analytic Limit total Degree C mul X mul prod le 18ce8d0c84cc
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit total Degree C mul X mul prod le 18ce8d0c84cc construction uses the P2 M Ground Theory Heights  Heights Analytic Limit total Degree C mul X mul prod le 18ce8d0c84cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PPolynomialInWeights.lean#L97-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PPolynomialInWeights.lean#L97-L105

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_totalDegree_C_mul_X_mul_prod_le_18ce8d0c84cc {κ : Type} (c : ℝ) (o : κ) (σ : Fin D → κ) :
    (MvPolynomial.C c * (MvPolynomial.X o * ∏ i, MvPolynomial.X (σ i)) :
      MvPolynomial κ ℝ).totalDegree ≤ D + 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«totalDegree_C_mul_X_mul_prod_le» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_totalDegree_C_mul_X_mul_prod_le_18ce8d0c84cc
