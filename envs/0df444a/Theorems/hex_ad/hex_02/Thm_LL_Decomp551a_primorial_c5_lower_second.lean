-- Prove2me | Theorems.hex_ad.hex_02.Thm_LL_Decomp551a_primorial_c5_lower_second
-- name    : LL_Decomp551a.primorial_c5_lower_second
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-11-17T15:39:51.940198+00:00
-- url     : https://prove2.me/theorems/ad0251fd-6a65-4ff3-a966-422322ca94df
-- title:
--   Primorial bound $n\#\cdot25^n<68^n$ for $2.0\cdot10^7<n\le2.4\cdot10^7$
-- statement:
--   For every natural number $n$ with $20000000<n\le24000000$, the primorial $n\#=\prod_{p\le n,\ p\text{ prime}}p$ satisfies $n\#\cdot25^n<68^n$. Equivalently, $\theta(n)<n\log(68/25)$ on this range, where $\theta(n)=\sum_{p\le n}\log p$.
-- source:
--   Derived from Schoenfeld, Math. Comp. 30, 1976, 337-360, p. 356, display 5.1*; used in Liu and Wang, Acta Arith. 105, 2002, 133-175.

import Mathlib

namespace LL_Decomp551a
theorem primorial_c5_lower_second (n : ℕ) (hn : 20000000 < n) (hn' : n ≤ 24000000) :
    primorial n * 25 ^ n < 68 ^ n := by sorry
end LL_Decomp551a
