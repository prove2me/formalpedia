-- Prove2me | Theorems.hex_c2.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPotential_lincomb_671d16cf4f90
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPotential_lincomb_671d16cf4f90
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:01:30.803834+00:00
-- url     : https://prove2.me/theorems/c2bd2675-795f-5e04-ad81-616f29fc1e4f
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit is Potential lincomb 671d16cf4f90: P2 M Ground Theory Heights  Heights Analytic Limit is Potential lincomb 671d16cf4f90
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit is Potential lincomb 671d16cf4f90 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit is Potential lincomb 671d16cf4f90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/ConvergenceStatements.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/ConvergenceStatements.lean#L51-L56

import Mathlib
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_02.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceRate
import Definitions.hex_46.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergySum
import Definitions.hex_ea.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Telescoping
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition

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
open MeasureTheory Filter Topology Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt ChartPartition locDens chartPartMeasure
  existsPartition)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ell errE)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPotential_lincomb_671d16cf4f90 : ∀ (m : ℕ) (c : Fin m → ℝ) (P : Fin m → LocPot X),
    (∀ i, IsPotential A (P i)) → IsPotential A (lincomb m c P)
  := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«isPotential_lincomb» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPotential_lincomb_671d16cf4f90
