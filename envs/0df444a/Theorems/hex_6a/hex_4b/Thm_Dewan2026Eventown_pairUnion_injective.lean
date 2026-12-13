-- Prove2me | Theorems.hex_6a.hex_4b.Thm_Dewan2026Eventown_pairUnion_injective
-- name    : Dewan2026Eventown.pairUnion_injective
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:02:30.676672+00:00
-- url     : https://prove2.me/theorems/6a4b10e4-a767-599e-8680-8240078b9468
-- title:
--   Distinct index sets give distinct unions
-- statement:
--   pairUnion is injective.
-- source:
--   A. Dewan, A Short Combinatorial Proof of the Eventown Theorem, arXiv:2612.16887 (2026), Construction in Section 1

import Definitions.hex_d2.hex_b8.Def_Dewan2026Eventown_Defs
import Mathlib

namespace Dewan2026Eventown

open Finset

theorem pairUnion_injective (n : ℕ) : Function.Injective (pairUnion n) := by
  sorry

end Dewan2026Eventown
