-- Prove2me | Theorems.hex_a4.hex_4f.Thm_GroundTheory_ProfCoh_coe_contractNth
-- name    : GroundTheory.ProfCoh.coe_contractNth
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:57:38.733938+00:00
-- url     : https://prove2.me/theorems/a44f554b-bb90-4ea9-b3e5-7129157c15f6
-- title:
--   Prof Coh: coe contract Nth
-- statement:
--   The Prof Coh construction uses the coe contract Nth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/EqZeroOfCohomologyInflThreeEqZero.lean#L97-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/EqZeroOfCohomologyInflThreeEqZero.lean#L97-L103

import Mathlib
import Definitions.hex_b9.hex_68.Def_GroundTheory_ProfiniteCohomology_InflationRestriction
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_9b.hex_bb.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_EqZeroOfCohomologyInflThreeEqZero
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
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [IsDiscreteRep A]
omit [TopologicalSpace G] [IsTopologicalGroup G]

theorem GroundTheory.ProfCoh.coe_contractNth {N : Subgroup G} {n : ℕ} (j : Fin (n + 1)) (g : Fin (n + 1) → N) (i : Fin n) :
    ((Fin.contractNth j (· * ·) g i : N) : G) = Fin.contractNth j (· * ·) (fun k => (g k : G)) i := by sorry
