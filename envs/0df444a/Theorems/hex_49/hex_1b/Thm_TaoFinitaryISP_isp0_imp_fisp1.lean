-- Prove2me | Theorems.hex_49.hex_1b.Thm_TaoFinitaryISP_isp0_imp_fisp1
-- name    : TaoFinitaryISP.isp0_imp_fisp1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:12:12.596901+00:00
-- url     : https://prove2.me/theorems/491bc925-d337-5af2-b2d4-1d4867bd2247
-- title:
--   Conjecture 8: ISP0 $\Rightarrow$ FISP1
-- statement:
--   ISP0 implies FISP1 (Conjecture 8 of the post): for every growth function $F$ and $\varepsilon>0$ there is $N_*$ such that every 1-band-limited contraction $T$ of $\ell^2(F(N_*))$ has some $0<N<N_*$ and unit vectors $v,w$ with $\sum_{j\ge N}|v_j|^2\le\varepsilon^2$, $\sum_{j\ge N}|w_j|^2\le\varepsilon^2$ and $|\langle T^nv,w\rangle|\le 1/F(N)$ for $0\le n\le F(N)$.
-- source:
--   T. Tao, Finitary consequences of the invariant subspace problem (blog post, 29 June 2010), https://terrytao.wordpress.com/2010/06/29/finitary-consequences-of-the-invariant-subspace-problem/, Conjecture 8 (FISP1)

import Mathlib
import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs
open scoped InnerProductSpace ENNReal NNReal

namespace TaoFinitaryISP

theorem isp0_imp_fisp1 : ISP0 → FISP1 := by sorry

end TaoFinitaryISP
