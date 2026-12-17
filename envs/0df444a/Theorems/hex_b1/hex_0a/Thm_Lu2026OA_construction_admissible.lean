-- Prove2me | Theorems.hex_b1.hex_0a.Thm_Lu2026OA_construction_admissible
-- name    : Lu2026OA.construction_admissible
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:14:05.60512+00:00
-- url     : https://prove2.me/theorems/b10a7ca9-9bdd-5db4-9d9b-c3142463fd29
-- title:
--   Construction 3.4 is admissible
-- statement:
--   For every s >= 5 with gcd(s, 6) = 1, the set L of Construction 3.4 (the closure of P under sigma and rho) is admissible.
-- source:
--   X.-N. Lu, Orthogonal arrays OA(3,6,v) exist for all odd v >= 5, arXiv:2612.20554 (2026), Construction 3.4 with Lemmas 3.6 to 3.9

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib

namespace Lu2026OA

theorem construction_admissible (s : ℕ) (hs : 5 ≤ s) (hcop : Nat.Coprime s 6) :
    IsAdmissible (Lset s) := by
  sorry

end Lu2026OA
