-- Prove2me | Theorems.hex_80.hex_13.Thm_BoundedPrimeGap_dhl_implies_gap_158
-- name    : BoundedPrimeGap.dhl_implies_gap_158
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-19T09:55:23.996291+00:00
-- url     : https://prove2.me/theorems/8013d44c-f573-5003-9157-28f22e921c50
-- title:
--   DHL[35,2] implies H_1 ≤ 158
-- statement:
--   If $\mathrm{DHL}[35,2]$ holds, then there are infinitely many primes $p$ with another prime $q$ satisfying $p<q\le p+158$. Apply $\mathrm{DHL}[35,2]$ to the explicit admissible $35$-tuple of diameter $158$: two primes in a translate differ by at most $158$, and a consecutive prime between them gives the bound (Theorem 5.89, `thm:joint_gaps`).
-- source:
--   Song and Yue, hexagon:2612.02650v1 — Theorem 5.89, thm:joint_gaps. https://hexagonmath.org/2612.02650v1

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2

namespace BoundedPrimeGap

theorem dhl_implies_gap_158 :
  DHL 35 2 →
    {p : ℕ | Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ p < q ∧ q ≤ p + 158}.Infinite := by
  sorry

end BoundedPrimeGap
