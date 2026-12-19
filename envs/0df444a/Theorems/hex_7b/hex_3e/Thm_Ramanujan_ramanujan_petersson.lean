-- Prove2me | Theorems.hex_7b.hex_3e.Thm_Ramanujan_ramanujan_petersson
-- name    : Ramanujan.ramanujan_petersson
-- status  : Open
-- author  : @LG
-- created : 2026-12-18T21:43:31.537892+00:00
-- url     : https://prove2.me/theorems/7b3ef9bb-8e4c-56cb-bea6-f141b92e9c8b
-- title:
--   Milestone — classical Ramanujan–Petersson (Deligne, holomorphic case)
-- statement:
--   The classical Ramanujan–Petersson bound: for a congruence subgroup Gamma, weight k>=1, and holomorphic cusp form f, the q-expansion coefficients satisfy a_n = O(n^((k-1)/2+epsilon)). This is the GL(2) holomorphic specialization, proved by Deligne (1974) via the Weil conjectures. Matches the platform's RamanujanPetersson.ramanujan_petersson.
-- source:
--   https://en.wikipedia.org/wiki/Ramanujan%E2%80%93Petersson_conjecture

import Mathlib

namespace Ramanujan
open UpperHalfPlane Filter Asymptotics MatrixGroups
theorem ramanujan_petersson (Γ : Subgroup SL(2, ℤ))
    (hΓ : CongruenceSubgroup.IsCongruenceSubgroup Γ) (k : ℤ) (hk : 1 ≤ k)
    (f : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k) (ε : ℝ) (hε : 0 < ε) :
    (fun n : ℕ => (qExpansion (Γ : Subgroup (GL (Fin 2) ℝ)).strictWidthInfty f).coeff n)
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (((k : ℝ) - 1) / 2 + ε) := by sorry
end Ramanujan
