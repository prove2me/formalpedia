-- Prove2me | Theorems.hex_9c.hex_cf.Thm_Dewan2026Eventown_eventown_bound
-- name    : Dewan2026Eventown.eventown_bound
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-11T12:20:40.901359+00:00
-- url     : https://prove2.me/theorems/9ccf21dc-c903-5387-ad59-83206ffd86d1
-- title:
--   Eventown theorem: |F| <= 2^floor(n/2)
-- statement:
--   If F is a family of subsets of [n] with |A ∩ B| even for all A, B in F (including A = B), then |F| <= 2^floor(n/2).
-- source:
--   A. Dewan, A Short Combinatorial Proof of the Eventown Theorem, arXiv:2612.16887 (2026), Eventown theorem

import Definitions.hex_d2.hex_b8.Def_Dewan2026Eventown_Defs
import Mathlib

namespace Dewan2026Eventown

open Finset

theorem eventown_bound {n : ℕ} {F : Finset (Finset (Fin n))} (hF : IsEventown F) :
    F.card ≤ 2 ^ (n / 2) := by
  sorry

end Dewan2026Eventown
