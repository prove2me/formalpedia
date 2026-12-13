-- Prove2me | Theorems.hex_74.hex_80.Thm_Lyu2026GHZDepth_exists_block_cut
-- name    : Lyu2026GHZDepth.exists_block_cut
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:02:34.462232+00:00
-- url     : https://prove2.me/theorems/74804b99-9750-509a-8252-07cacf63ed24
-- title:
--   Every k-partition contains a cut
-- statement:
--   Every k-partition pi has a block B that is a cut representative (it avoids qubit 0) and is a union of blocks of pi.
-- source:
--   L. Lyu, Exact Entanglement Depth of Noisy GHZ States, arXiv:2612.13849 (2026), Eq. (2), feasibility

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib

namespace Lyu2026GHZDepth

open Finset

theorem exists_block_cut {N k : ℕ} {π : QPartition N} (hπ : IsKPartition k π) :
    ∃ B ∈ π.parts, B ∈ cutReps N ∧ CutIn π B := by
  sorry

end Lyu2026GHZDepth
