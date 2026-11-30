-- Prove2me | Theorems.hex_7e.hex_07.Thm_GroundTheory_Automorphic_CuspidalProjection_avgWeight_lt_top
-- name    : GroundTheory.Automorphic.CuspidalProjection.avgWeight_lt_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:43:00.452595+00:00
-- url     : https://prove2.me/theorems/7e077ca2-f183-4bfc-a9db-b6c21efd189e
-- title:
--   Cuspidal Projection: avg Weight lt top
-- statement:
--   The Cuspidal Projection construction uses the avg Weight lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/Unfold.lean#L66-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/Unfold.lean#L66-L78

import Mathlib
import Definitions.hex_ad.hex_f1.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Unfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function Filter Topology
open scoped ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalProjection
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {B : Type*} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [SecondCountableTopology B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  {u : B → G}
variable {ν : Measure B}

theorem GroundTheory.Automorphic.CuspidalProjection.avgWeight_lt_top [IsFiniteMeasureOnCompacts ν] (hu : IsProperHom u) {β : G → ℝ}
    (hβc : HasCompactSupport β) (hβ1 : ∀ x, β x ≤ 1) (z : G) : avgWeight ν u β z < ∞ := by sorry
