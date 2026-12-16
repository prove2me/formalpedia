-- Prove2me | Theorems.hex_4c.hex_bf.Thm_CuiWangWei2026_pad_efx
-- name    : CuiWangWei2026.pad_efx
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:17:34.90009+00:00
-- url     : https://prove2.me/theorems/4cbfcc94-c655-52c6-b33a-40defc15910f
-- title:
--   Discarding dummy goods keeps EFX
-- statement:
--   If the instance padded with extra goods that every agent ignores admits a complete EFX allocation, so does the original instance.
-- source:
--   G. Cui, Z. Wang and Z. Wei, The Exact Threshold for EFX with Monotone Valuations, arXiv:2612.20620 (2026), Section 1, Why seven goods?

import Definitions.hex_c6.hex_bc.Def_CuiWangWei2026_Defs
import Mathlib

namespace CuiWangWei2026

open Finset

theorem pad_efx (n m m' : ℕ) (hmm : m ≤ m') (v : Valuations n m)
    (hpad : HasCompleteEFX (fun i (S : Finset (Fin m')) =>
      v i (univ.filter fun g : Fin m => Fin.castLE hmm g ∈ S))) :
    HasCompleteEFX v := by
  sorry

end CuiWangWei2026
