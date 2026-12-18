-- Prove2me | Theorems.hex_66.hex_13.Thm_Lu2026OA_thm_oa
-- name    : Lu2026OA.thm_oa
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:13:29.923972+00:00
-- url     : https://prove2.me/theorems/6613c2df-14dd-5a9d-9e00-ca77dcea7b6a
-- title:
--   Theorem 1.1: OA(3, 6, v) exists for odd v exactly when v >= 5, and is then resolvable
-- statement:
--   For odd v > 1, an OA(3, 6, v) exists if and only if v >= 5; when v >= 5 a resolvable OA(3, 6, v) exists.
-- source:
--   X.-N. Lu, Orthogonal arrays OA(3,6,v) exist for all odd v >= 5, arXiv:2612.20554 (2026), Theorem 1.1

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib

namespace Lu2026OA

theorem thm_oa (v : ℕ) (hodd : Odd v) (hv : 1 < v) :
    (HasOA 3 6 v ↔ 5 ≤ v) ∧ (5 ≤ v → HasResolvableOA 6 v) := by
  sorry

end Lu2026OA
