-- Prove2me | Theorems.hex_64.hex_3a.Thm_CuiWangWei2026_one_step
-- name    : CuiWangWei2026.one_step
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:16:20.276125+00:00
-- url     : https://prove2.me/theorems/643a7f62-5128-5c62-b4a0-5f011a9a4dc2
-- title:
--   One step: add a spare to an unenvied singleton
-- statement:
--   If X is an EFX allocation, g is unassigned, agent k holds an unenvied singleton {h}, and every agent values her bundle at least as much as g, then giving {g, h} to k is again an EFX allocation.
-- source:
--   G. Cui, Z. Wang and Z. Wei, The Exact Threshold for EFX with Monotone Valuations, arXiv:2612.20620 (2026), Section 1, One step

import Definitions.hex_c6.hex_bc.Def_CuiWangWei2026_Defs
import Mathlib

namespace CuiWangWei2026

open Finset

theorem one_step (n m : ℕ) (v : Valuations n m) (hv : IsMonotoneVal v)
    (X : Fin n → Finset (Fin m)) (hX : IsAllocation X) (hE : IsEFX v X)
    (g h : Fin m) (k : Fin n) (hg : g ∈ spares X) (hk : X k = {h})
    (hunenv : ∀ j, v j {h} ≤ v j (X j)) (hguar : ∀ j, v j {g} ≤ v j (X j)) :
    IsAllocation (Function.update X k {g, h}) ∧ IsEFX v (Function.update X k {g, h}) := by
  sorry

end CuiWangWei2026
