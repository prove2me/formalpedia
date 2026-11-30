-- Prove2me | Theorems.hex_a0.hex_ea.Thm_GroundTheory_ProfCoh_superRelIndex_eq_iSup
-- name    : GroundTheory.ProfCoh.superRelIndex_eq_iSup
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T23:51:07.430848+00:00
-- url     : https://prove2.me/theorems/a0eab67d-cf36-44da-b20e-232b32895730
-- title:
--   Prof Coh: super Rel Index eq i Sup
-- statement:
--   The Prof Coh construction uses the super Rel Index eq i Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/OfNatRelIndexSupAntitone.lean#L101-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/OfNatRelIndexSupAntitone.lean#L101-L135

import Mathlib
import Definitions.hex_02.hex_a0.Def_GroundTheory_ProfiniteCohomology_OpenNormal
import Definitions.hex_9f.hex_8c.Def_GroundTheory_ProfiniteCohomology_Supernatural
import Definitions.hex_d8.hex_ef.Def_GroundTheory_ProfiniteCohomology_OfNatRelIndexSupAntitone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open Topology
variable {G : Type*} [Group G]
variable [TopologicalSpace G]
variable [IsTopologicalGroup G] [CompactSpace G]

theorem GroundTheory.ProfCoh.superRelIndex_eq_iSup [TotallyDisconnectedSpace G] {K H : Subgroup G} (hKH : K ≤ H) :
    superRelIndex K H =
      ⨆ U : OpenNormalSubgroup G, Supernatural.ofNat ((K ⊔ (U : Subgroup G)).relIndex H) := by sorry
