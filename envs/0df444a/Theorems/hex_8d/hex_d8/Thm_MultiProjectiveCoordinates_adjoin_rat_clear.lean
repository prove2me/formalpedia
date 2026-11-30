-- Prove2me | Theorems.hex_8d.hex_d8.Thm_MultiProjectiveCoordinates_adjoin_rat_clear
-- name    : MultiProjectiveCoordinates.adjoin_rat_clear
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:27:24.584131+00:00
-- url     : https://prove2.me/theorems/8dd8d8d5-5bc5-5f41-b20d-c2c6a81bbeef
-- title:
--   Multi Projective Coordinates: adjoin rat clear
-- statement:
--   The Multi Projective Coordinates construction uses the adjoin rat clear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/RationalSupMetrics/ExistsIntegerMultipleInLattice.lean#L11-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/RationalSupMetrics/ExistsIntegerMultipleInLattice.lean#L11-L36

import Mathlib
import Definitions.hex_4e.hex_2c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SectionInputs
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_a9.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingPieces
import Definitions.hex_50.hex_b1.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_ExistsIntegerMultipleInLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.Small Filter Topology
open MultiProjectiveCoordinates

theorem MultiProjectiveCoordinates.adjoin_rat_clear {Ω : Type} [Field Ω] [CharZero Ω] (T : Set Ω) (x : Ω) (hx : x ∈ Algebra.adjoin ℚ T) :
    ∃ N : ℕ, 0 < N ∧ (N : Ω) * x ∈ Algebra.adjoin ℤ T := by sorry
