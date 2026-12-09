-- Prove2me | Theorems.hex_c8.hex_53.Thm_PPSLattice_GarbRows_prepareReplay_ideal_exact
-- name    : PPSLattice.GarbRows.prepareReplay_ideal_exact
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T02:53:45.909308+00:00
-- url     : https://prove2.me/theorems/c8536398-60b1-55c9-b4f9-c6bc553d310c
-- title:
--   Exact equality of the ideal oracle garbling replays
-- statement:
--   Normalize the unused clock bits, then sample the prelude as independent fixed-width fields. The lazy oracle batch is a uniform indexed table. The marked activation uses a fresh row with the same joint law after conditioning on all other nonce blocks. Its adaptive prefix and suffix are replayed exactly.
-- source:
--   Adaptive point-and-permute garbling from a uniform pseudorandom-function family, used by the lattice-based broadcast encryption mission.

import Definitions.hex_50.hex_1e.Def_PPSLattice_PointAndPermuteNativeReplay

set_option autoImplicit false
open QAlgorithms.Complexity PPSLattice OAI.MetricKMedian.Binary.Automatic
open PPSLattice.GarbRows PPSLattice.UniformPRF

theorem PPSLattice.GarbRows.prepareReplay_ideal_exact (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n : ℕ) (hn : 1 ≤ n) :
    idealGame (batchAdversary (prepareReplay A false) (straightReplay A.f (prfWord F))
      (replayCollectionBudget A)) n =
    idealGame (batchAdversary (prepareReplay A true) (straightReplay A.f (prfWord F))
      (replayCollectionBudget A)) n := by sorry
