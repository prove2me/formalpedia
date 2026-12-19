-- Prove2me | Theorems.hex_8c.hex_eb.Thm_Aird2026_child_projUnit_prime_odd
-- name    : Aird2026.child_projUnit_prime_odd
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-18T19:23:25.369728+00:00
-- url     : https://prove2.me/theorems/8cebe580-86c0-5f26-8cf4-da2726d7b42c
-- title:
--   Rank of U/U^q for odd prime q
-- statement:
--   For odd prime q, U/U^q is elementary abelian of rank c_q(m): by CRT, U is the product of the unit groups of the prime powers p^k; Z_{p^k}^* is cyclic of order p^{k-1}(p-1) for odd p, and has q-rank 1 iff q | p-1 or (q=p and k>=2); the 2-power factor has no odd torsion.
-- source:
--   child lemma of Aird2026.cor_proj_unit_rank_odd

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
open Matrix
open scoped MatrixGroups
open Aird2026

theorem Aird2026.child_projUnit_prime_odd (q m : ℕ) (hm : 2 ≤ m) (hq : q.Prime) (hq2 : q ≠ 2) :
    projUnitRank q m = cq q m := by sorry
