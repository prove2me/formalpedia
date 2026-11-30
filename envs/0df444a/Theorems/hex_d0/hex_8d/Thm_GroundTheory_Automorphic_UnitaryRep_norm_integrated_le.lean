-- Prove2me | Theorems.hex_d0.hex_8d.Thm_GroundTheory_Automorphic_UnitaryRep_norm_integrated_le
-- name    : GroundTheory.Automorphic.UnitaryRep.norm_integrated_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T12:53:34.647668+00:00
-- url     : https://prove2.me/theorems/d08dfc6a-ab99-5dfc-8a54-f55d835d3c1a
-- title:
--   Unitary Rep: norm integrated le
-- statement:
--   The Unitary Rep construction uses the norm integrated le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryRepresentations/Integrated.lean#L111-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryRepresentations/Integrated.lean#L111-L112

import Mathlib
import Definitions.hex_5b.hex_4c.Def_GroundTheory_AutomorphicForms_UnitaryRepresentations_IsInvariantIffCommuteStarProjection
import Definitions.hex_9a.hex_ae.Def_GroundTheory_AutomorphicForms_UnitaryRepresentations_Integrated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryRep
open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (π : UnitaryRep G H) (μ : Measure G)

theorem GroundTheory.Automorphic.UnitaryRep.norm_integrated_le (f : G →₁[μ] ℂ) : ‖π.integrated μ f‖ ≤ ‖f‖ := by sorry
