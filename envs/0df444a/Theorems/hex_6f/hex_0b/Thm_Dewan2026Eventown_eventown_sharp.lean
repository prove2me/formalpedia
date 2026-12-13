-- Prove2me | Theorems.hex_6f.hex_0b.Thm_Dewan2026Eventown_eventown_sharp
-- name    : Dewan2026Eventown.eventown_sharp
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T14:58:58.250476+00:00
-- url     : https://prove2.me/theorems/6f0b1af0-4171-542e-ace7-81af26b5083d
-- title:
--   The Eventown bound is sharp
-- statement:
--   For every n there is an Eventown family of subsets of [n] with exactly 2^floor(n/2) members.
-- source:
--   A. Dewan, A Short Combinatorial Proof of the Eventown Theorem, arXiv:2612.16887 (2026), Eventown theorem (sharpness) and the construction in Section 1

import Definitions.hex_d2.hex_b8.Def_Dewan2026Eventown_Defs
import Mathlib

namespace Dewan2026Eventown

open Finset

theorem eventown_sharp (n : ℕ) : ∃ F : Finset (Finset (Fin n)), IsEventown F ∧ F.card = 2 ^ (n / 2) := by
  sorry

end Dewan2026Eventown
