-- Prove2me | Theorems.hex_7f.hex_19.Thm_P2M_GroundTheory_Variant__N1_mem_initialCoordSubspace_b9dbb366d121
-- name    : P2M_GroundTheory_Variant__N1_mem_initialCoordSubspace_b9dbb366d121
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:55:42.150915+00:00
-- url     : https://prove2.me/theorems/7f19479f-025e-56f7-ab33-3aface9569e4
-- title:
--   P2 M Ground Theory Variant  N1 mem initial Coord Subspace b9dbb366d121: P2 M Ground Theory Variant  N1 mem initial Coord Subspace b9dbb366d121
-- statement:
--   The P2 M Ground Theory Variant  N1 mem initial Coord Subspace b9dbb366d121 construction uses the P2 M Ground Theory Variant  N1 mem initial Coord Subspace b9dbb366d121 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PowerSubgroups/CountableNeighbourhoods/SingleMemInitialCoordSubspace.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PowerSubgroups/CountableNeighbourhoods/SingleMemInitialCoordSubspace.lean#L17-L19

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

theorem P2M_GroundTheory_Variant__N1_mem_initialCoordSubspace_b9dbb366d121 {K : Type*} [Field K] {n k : ℕ} (v : Fin n → K) :
    v ∈ (initialCoordSubspace k : Submodule K (Fin n → K)) ↔ ∀ i : Fin n, k ≤ (i : ℕ) → v i = 0 := by sorry

alias «GroundTheory».«Variant₂».«N1».«mem_initialCoordSubspace» := P2M_GroundTheory_Variant__N1_mem_initialCoordSubspace_b9dbb366d121
