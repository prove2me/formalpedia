-- Prove2me | Theorems.hex_96.hex_13.Thm_TaoFinitaryISP_isp1_iff_isp2
-- name    : TaoFinitaryISP.isp1_iff_isp2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:06:29.01999+00:00
-- url     : https://prove2.me/theorems/9613b89b-e5e9-56ba-9295-fe039c03c0c8
-- title:
--   Conjecture 5: ISP1 $\iff$ ISP2
-- statement:
--   ISP1 is equivalent to ISP2: for every growth function $F$ and every $F$-tight contraction $T$ of $\ell^2(\mathbf N)$ there are $0<N_1<N_2<\cdots$ and $F,N_1,N_2,\dots$-tight unit vectors $v,w$ with $\langle T^nv,w\rangle=0$ for all $n\ge0$.
-- source:
--   T. Tao, Finitary consequences of the invariant subspace problem (blog post, 29 June 2010), https://terrytao.wordpress.com/2010/06/29/finitary-consequences-of-the-invariant-subspace-problem/, Conjecture 5 (ISP2) and the argument that it is equivalent to ISP1

import Mathlib
import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs
open scoped InnerProductSpace ENNReal NNReal

namespace TaoFinitaryISP

theorem isp1_iff_isp2 : ISP1 ↔ ISP2 := by sorry

end TaoFinitaryISP
