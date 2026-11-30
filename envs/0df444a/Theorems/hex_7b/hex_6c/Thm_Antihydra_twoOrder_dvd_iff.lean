-- Prove2me | Theorems.hex_7b.hex_6c.Thm_Antihydra_twoOrder_dvd_iff
-- name    : Antihydra.twoOrder_dvd_iff
-- status  : Proved
-- author  : @sammas24
-- created : 2026-11-28T16:07:19.603058+00:00
-- url     : https://prove2.me/theorems/7b6c6e0b-d220-4e6c-88ff-14e8cce711e3
-- title:
--   Dyadic order is characterized by powers of two dividing a positive integer
-- statement:
--   For a positive natural number $m$, let $v_2(m)$ be the recursively defined dyadic order `Antihydra.twoOrder`. For every natural exponent $k$,
--
--   $$2^k\mid m\quad\Longleftrightarrow\quad k\le v_2(m).$$
--
--   This bridges the recursive odd-run reserve and ordinary divisibility. Positivity of $m$ is essential: the implementation sets its order at zero to zero, whereas every power of two divides zero. The lemma is independent of any orbit or counter.
-- source:
--   Elementary supporting derivation from the recursive AntihydraTwoOrder definition and the BMO#2 recurrence, beaver_math_olympiad_problem_2_antihydra, https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Other/BeaverMathOlympiad.lean. These supporting valuation and avoidance statements are not quoted from that source.

import Definitions.hex_14.hex_65.Def_AntihydraTwoOrder

theorem Antihydra.twoOrder_dvd_iff (m : Nat) (hm : 0 < m) (k : Nat) :
    2 ^ k ∣ m ↔ k ≤ Antihydra.twoOrder m := by sorry
