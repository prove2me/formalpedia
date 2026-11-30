-- Prove2me | Theorems.hex_63.hex_1f.Thm_GroundTheory_Automorphic_hasBasis_nhds_compactOpenSubgroup
-- name    : GroundTheory.Automorphic.hasBasis_nhds_compactOpenSubgroup
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T07:54:49.748654+00:00
-- url     : https://prove2.me/theorems/631ff640-74ed-4f6f-a8bc-ae654c92385f
-- title:
--   Automorphic: has Basis nhds compact Open Subgroup
-- statement:
--   The Automorphic construction uses the has Basis nhds compact Open Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LocallyProfinite.lean#L60-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LocallyProfinite.lean#L60-L66

import Mathlib
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Set Filter Topology MeasureTheory
open scoped Pointwise
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem GroundTheory.Automorphic.hasBasis_nhds_compactOpenSubgroup (g : G) :
    (𝓝 g).HasBasis (fun K : OpenSubgroup G => IsCompact (K : Set G))
      (fun K => g • (K : Set G)) := by sorry
