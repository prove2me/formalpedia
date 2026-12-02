-- Prove2me | Theorems.hex_75.hex_da.Thm_GlobalTheory_T_heights_nonneg_of_intersection_system
-- name    : GlobalTheory.T.heights_nonneg_of_intersection_system
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:20:55.208368+00:00
-- url     : https://prove2.me/theorems/75da6521-eb47-5c83-9eb7-45af2f78bf2f
-- title:
--   T: heights nonneg of intersection system
-- statement:
--   The T construction uses the heights nonneg of intersection system property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HeightsNonnegOfIntersectionSystemStatement.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HeightsNonnegOfIntersectionSystemStatement.lean#L16-L17

import Mathlib
import Definitions.hex_00.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HeightsNonnegOfIntersectionSystem
import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_1c.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPieceDegree
import Definitions.hex_a9.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingPieces
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
import Definitions.hex_b0.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPushDown
import Definitions.hex_97.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HeightsNonnegOfIntersectionSystemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.heights_nonneg_of_intersection_system : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω) (D : ℕ) (A : HermLine ι) (II : IntersectionSystem) (q : ℕ) (w : Fin q → Ω), IsIntersectionSystem II → IsArithVar (mCoordIdeal y) (D + 1) → Birational y → IsSmoothHerm A → (∀ j, w j ∈ chartLat y A.a 1) → KH.GeneratesOn y A.a w → (∀ j, IsSmallH (mCoordIdeal y) y A 1 (w j)) → HeightsNonneg II (mCoordIdeal y) A := by sorry
