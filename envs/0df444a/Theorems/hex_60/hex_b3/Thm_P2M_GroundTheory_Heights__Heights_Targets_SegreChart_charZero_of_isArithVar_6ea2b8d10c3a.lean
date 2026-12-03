-- Prove2me | Theorems.hex_60.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_Targets_SegreChart_charZero_of_isArithVar_6ea2b8d10c3a
-- name    : P2M_GroundTheory_Heights__Heights_Targets_SegreChart_charZero_of_isArithVar_6ea2b8d10c3a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T23:00:40.605152+00:00
-- url     : https://prove2.me/theorems/60b32885-b9ea-5101-adae-eaab55f9505d
-- title:
--   P2 M Ground Theory Heights  Heights Targets Segre Chart char Zero of is Arith Var 6ea2b8d10c3a: P2 M Ground Theory Heights  Heights Targets Segre Chart char Zero of is Arith Var 6ea2b8d10c3a
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Segre Chart char Zero of is Arith Var 6ea2b8d10c3a construction uses the P2 M Ground Theory Heights  Heights Targets Segre Chart char Zero of is Arith Var 6ea2b8d10c3a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/SegreChart.lean#L59-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/SegreChart.lean#L59-L65

import Mathlib
import Definitions.hex_7b.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveClosedPointChart
import Definitions.hex_30.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_Assembly
import Definitions.hex_b1.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCoordCurveAlgebraic
import Definitions.hex_55.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_SegreChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.SegreChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_Targets_SegreChart_charZero_of_isArithVar_6ea2b8d10c3a {y : (Σ k, ι k) → Ω} (hP : IsArithVar (mCoordIdeal y) 1) : CharZero Ω := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«SegreChart».«charZero_of_isArithVar» := P2M_GroundTheory_Heights__Heights_Targets_SegreChart_charZero_of_isArithVar_6ea2b8d10c3a
