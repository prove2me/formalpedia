-- Prove2me | Theorems.hex_61.hex_dc.Thm_GroundTheory_Automorphic_CuspidalProjection_measurable_avgWeight
-- name    : GroundTheory.Automorphic.CuspidalProjection.measurable_avgWeight
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:42:52.83603+00:00
-- url     : https://prove2.me/theorems/61dc6c45-9ea6-43b6-8747-10a988dfe60d
-- title:
--   Cuspidal Projection: measurable avg Weight
-- statement:
--   The Cuspidal Projection construction uses the measurable avg Weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/Unfold.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/Unfold.lean#L51-L56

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

theorem GroundTheory.Automorphic.CuspidalProjection.measurable_avgWeight [SFinite ν] (hu : IsProperHom u) {β : G → ℝ} (hβ : Continuous β) :
    Measurable (avgWeight ν u β) := by sorry
