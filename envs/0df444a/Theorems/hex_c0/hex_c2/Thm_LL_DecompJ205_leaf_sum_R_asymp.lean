-- Prove2me | Theorems.hex_c0.hex_c2.Thm_LL_DecompJ205_leaf_sum_R_asymp
-- name    : LL_DecompJ205.leaf_sum_R_asymp
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-04T22:41:34.449212+00:00
-- url     : https://prove2.me/theorems/c0c2dec1-d673-5a07-8b10-05f5a67aa957
-- title:
--   $\sum_{|n|\le K}R(N+n)\sim2KN$ under $J(N,K)=o(K^2N)$
-- statement:
--   For every function $K:\mathbb N\to\mathbb N$ the proposition $\mathrm{SumRAsymp}(K)$ holds: if eventually $1\le K(N)\le N/\log^3N$ and $J(N,K(N))/(K(N)^2N)\to0$, then $\sum_{N-K(N)\le n\le N+K(N)}R(n)\sim2K(N)N$.
-- source:
--   D. A. Goldston, Glasgow Math. J. 32, 1990, page 292

import Mathlib
import Definitions.hex_70.hex_19.Def_LL_DecompJ205_Jg
import Definitions.hex_7f.hex_0e.Def_LL_DecompJ205_Rg
import Definitions.hex_bc.hex_49.Def_LL_DecompJ205_SumRAsymp

open Real Chebyshev Finset Filter Topology

namespace LL_DecompJ205
theorem leaf_sum_R_asymp (K : ℕ → ℕ) : SumRAsymp K := by sorry
end LL_DecompJ205
