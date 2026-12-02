-- Prove2me | Theorems.hex_d4.hex_25.Thm_CountingLinExt33_deadline_dp_time
-- name    : CountingLinExt33.deadline_dp_time
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:21:26.203028+00:00
-- url     : https://prove2.me/theorems/d425d94d-33bd-5c86-ba17-2cdb72cef40d
-- title:
--   §3.4 — the pattern-enumeration and deadline DP algorithm runs in $O^*(2^k\binom nk)$ when $k<n/2$
-- statement:
--   Let $P$ be an $n$-element poset, $b=\mathrm{width}(P)$ and $k=n-b$. If $k<n/2$, then $e(P)$ can be computed deterministically in
--   $$O^*\Bigl(2^{k}\binom nk\Bigr)$$
--   time and space (by enumerating the compatible patterns of a maximum antichain and evaluating the deadline dynamic program layer by layer).
--
--   **Formalization Note** One program and constants $c,d$: on every valid encoding of a poset with $2k<n$ it halts with $e(P)$ in register $0$ within logarithmic cost and space $c(n+1)^d\,2^k\binom nk$. Nothing is asserted for posets with $2k\ge n$.
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), §3.4, p. 6 ("Evaluating the DP layer by layer … therefore takes $O^*(2^k\binom nk)$ time and space in total"), used in the proof of Theorem 2

import Mathlib
import Definitions.hex_da.hex_aa.Def_MinrankTW_RAM
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics
import Definitions.hex_3e.hex_e7.Def_CountingLinExt33_Machine

open CountingLinExt33.Main MinrankTW

namespace CountingLinExt33

theorem deadline_dp_time :
    CountsInStarTime (fun n P => 2 * (n - width P) < n)
      (fun n P => (2 : ℝ) ^ (n - width P) * (Nat.choose n (n - width P) : ℝ)) := by sorry

end CountingLinExt33
