-- Prove2me | Theorems.hex_8f.hex_7d.Thm_Lu2026OA_lem_minus
-- name    : Lu2026OA.lem_minus
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:17:19.439028+00:00
-- url     : https://prove2.me/theorems/8f7d90e0-8c04-5ab9-9c83-9fb2b5468908
-- title:
--   Lemma 3.8: the values +-lambda(z - x0 + x1 + x2) on H
-- statement:
--   For s >= 5 coprime to 6, the values lambda(z - x0 + x1 + x2) and their negatives over H are exactly the nonzero elements of Z_{3s}.
-- source:
--   X.-N. Lu, Orthogonal arrays OA(3,6,v) exist for all odd v >= 5, arXiv:2612.20554 (2026), Lemma 3.8

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib

namespace Lu2026OA

theorem lem_minus (s : ℕ) (hs : 5 ≤ s) (hcop : Nat.Coprime s 6) :
    ∀ y : ZMod (3 * s), y ≠ 0 ↔
      y ∈ ((Hset s).image (fun q => lam s * (q.2.2.2 - q.1 + q.2.1 + q.2.2.1)) ∪
      (Hset s).image (fun q => -(lam s * (q.2.2.2 - q.1 + q.2.1 + q.2.2.1)))) := by
  sorry

end Lu2026OA
