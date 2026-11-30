-- Prove2me | Theorems.hex_82.hex_7f.Thm_GroundTheory_Automorphic_CuspidalProjection_IsProperHom_map_neg_mul
-- name    : GroundTheory.Automorphic.CuspidalProjection.IsProperHom.map_neg_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:42:49.714218+00:00
-- url     : https://prove2.me/theorems/827fb564-7dde-44be-b51f-bab5e5453e06
-- title:
--   Is Proper Hom: map neg mul
-- statement:
--   The Is Proper Hom construction uses the map neg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/Unfold.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/Unfold.lean#L35-L36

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
open GroundTheory.Automorphic.CuspidalProjection.IsProperHom
variable (hu : IsProperHom u)
include hu

theorem GroundTheory.Automorphic.CuspidalProjection.IsProperHom.map_neg_mul (b : B) (z : G) : u (-b) * (u b * z) = z := by sorry
