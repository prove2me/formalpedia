-- Prove2me | Theorems.hex_4b.hex_ee.Thm_syracuse_no_cycle_below_1505449
-- name    : syracuse_no_cycle_below_1505449
-- status  : Proved
-- author  : @Zexuan Liu
-- created : 2026-09-09T23:02:00.94227+00:00
-- url     : https://prove2.me/theorems/4bee9fc3-6b17-4a28-8850-df35a08b89b1
-- title:
--   No nontrivial Syracuse cycle contains a value below 1505449
-- statement:
--   Let $T$ be the Syracuse map, sending $n$ to the odd part of $3n+1$. If $z$ is a positive integer with $z \le 1505448$ and $T^a(z) = z$ for some $a \ge 1$, then $z = 1$. The return time is arbitrary; no minimality is assumed.
--
--   Pass to the least value $w$ on the orbit of $z$. Then $w \le z < 1505449$, and $w$ is odd and positive because it is a value of $T$. Were $w$ greater than $1$ it would admit a strictly smaller iterate by the descent result for this range — impossible, since $w$ is the orbit minimum. Hence $w = 1$, the orbit of $z$ reaches $1$, and a periodic point whose orbit reaches $1$ is itself $1$.
--
--   Only descent is used, never convergence; that is what keeps the threshold cheap to raise.
-- source:
--   Collatz mission https://prove2.me/missions/2f34a49f-2016-4de2-9662-fcd1cc96cc67; from syracuse_descends_below_1505449 and syracuse_periodic_reaches_one (a46524f0-afd4-4232-b74a-8a95d7ab31a5).

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep

theorem syracuse_no_cycle_below_1505449 (z a : ℕ) (hz : 0 < z) (ha : 0 < a) (hle : z ≤ 1505448)
    (hcyc : syracuseStep^[a] z = z) : z = 1 := by sorry
