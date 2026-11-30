-- Prove2me | Theorems.hex_5f.hex_24.Thm_P2M_GroundTheory_Variant__N1_finrank_initialCoordSubspace_f27b53e5e746
-- name    : P2M_GroundTheory_Variant__N1_finrank_initialCoordSubspace_f27b53e5e746
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:23:09.068529+00:00
-- url     : https://prove2.me/theorems/5f24921a-cdc9-4d56-a5c4-9a6a191aa453
-- title:
--   P2 M Ground Theory Variant  N1 finrank initial Coord Subspace f27b53e5e746: P2 M Ground Theory Variant  N1 finrank initial Coord Subspace f27b53e5e746
-- statement:
--   The P2 M Ground Theory Variant  N1 finrank initial Coord Subspace f27b53e5e746 construction uses the P2 M Ground Theory Variant  N1 finrank initial Coord Subspace f27b53e5e746 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PowerSubgroups/CountableNeighbourhoods/SingleMemInitialCoordSubspace.lean#L28-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PowerSubgroups/CountableNeighbourhoods/SingleMemInitialCoordSubspace.lean#L28-L63

import Mathlib
import Definitions.hex_93.hex_4b.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_SingleMemInitialCoordSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Variant₂ GroundTheory.Variant₂.N1

theorem P2M_GroundTheory_Variant__N1_finrank_initialCoordSubspace_f27b53e5e746 {K : Type*} [Field K] {n k : ℕ} (h : k ≤ n) :
    Module.finrank K (initialCoordSubspace k : Submodule K (Fin n → K)) = k := by sorry

alias «GroundTheory».«Variant₂».«N1».«finrank_initialCoordSubspace» := P2M_GroundTheory_Variant__N1_finrank_initialCoordSubspace_f27b53e5e746
