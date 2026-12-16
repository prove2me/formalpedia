-- Prove2me | Theorems.hex_86.hex_3c.Thm_Lu2026OA_dm_of_construction
-- name    : Lu2026OA.dm_of_construction
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:16:43.414833+00:00
-- url     : https://prove2.me/theorems/863ca777-0ae3-553e-a500-dd0839b98858
-- title:
--   Theorem 3.1 from the admissibility of Construction 3.4
-- statement:
--   Assuming Construction 3.4 is admissible for every s >= 5 coprime to 6, Z_{3s} admits a four-row difference matrix with an adder for every such s.
-- source:
--   X.-N. Lu, Orthogonal arrays OA(3,6,v) exist for all odd v >= 5, arXiv:2612.20554 (2026), Section 3, proof of Theorem 3.1

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib

namespace Lu2026OA

theorem dm_of_construction
    (hC : ∀ s : ℕ, 5 ≤ s → Nat.Coprime s 6 → IsAdmissible (Lset s)) :
    ∀ s : ℕ, 5 ≤ s → Nat.Coprime s 6 → HasDMAdder (ZMod (3 * s)) := by
  sorry

end Lu2026OA
