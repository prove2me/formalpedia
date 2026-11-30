-- Prove2me | Theorems.hex_ab.hex_b8.Thm_GlobalTheory_T_exists_smooth_conj_invariant_metric
-- name    : GlobalTheory.T.exists_smooth_conj_invariant_metric
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:08:10.247764+00:00
-- url     : https://prove2.me/theorems/abb8f80c-e925-52ad-9d7b-f75b5810ed45
-- title:
--   T: exists smooth conj invariant metric
-- statement:
--   The T construction uses the exists smooth conj invariant metric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsSmoothConjInvariantMetricStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsSmoothConjInvariantMetricStatement.lean#L12-L13

import Mathlib
import Definitions.hex_70.hex_26.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsSmoothConjInvariantMetric
import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_16.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsSmoothConjInvariantMetricStatement
import Theorems.hex_4a.hex_cd.Thm_GlobalTheory_CompanionTheory_Relay_exists_smooth_conj_invariant_metric

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_smooth_conj_invariant_metric : ∀ (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (a : K → ℤ), ∃ A : HermLine J, A.a = a ∧ IsSmoothHerm A ∧ IsConjInvariantH A := by sorry
