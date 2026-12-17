-- Prove2me | Theorems.hex_8e.hex_cb.Thm_Lu2026OA_lem_x
-- name    : Lu2026OA.lem_x
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:16:55.859086+00:00
-- url     : https://prove2.me/theorems/8ecb89e4-a69c-53b7-9af3-b72287fa0eff
-- title:
--   Lemma 3.6: the values +-x0 on H
-- statement:
--   For s >= 5 coprime to 6, the values x0 and -x0 over the quadruples of H cover exactly the nonzero elements of Z_{3s}.
-- source:
--   X.-N. Lu, Orthogonal arrays OA(3,6,v) exist for all odd v >= 5, arXiv:2612.20554 (2026), Lemma 3.6

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib

namespace Lu2026OA

theorem lem_x (s : ℕ) (hs : 5 ≤ s) (hcop : Nat.Coprime s 6) :
    ∀ y : ZMod (3 * s), y ≠ 0 ↔
      y ∈ ((Hset s).image (fun q => q.1) ∪ (Hset s).image (fun q => -q.1)) := by
  sorry

end Lu2026OA
