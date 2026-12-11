-- Prove2me | Theorems.hex_4b.hex_66.Thm_TaoFinitaryISP_isp0_iff_fisp0
-- name    : TaoFinitaryISP.isp0_iff_fisp0
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:10:39.121152+00:00
-- url     : https://prove2.me/theorems/4b665edc-bb55-5d76-8509-ae2df09a9a4b
-- title:
--   Tao (2010): ISP0 $\iff$ FISP0
-- statement:
--   The invariant subspace problem ISP0 (every bounded operator on an infinite-dimensional complex Hilbert space has a closed invariant subspace other than $\{0\}$ and $H$) is equivalent to the finitary statement FISP0: for every growth function $F$ and every barrier $\mathcal T$ there is $N_*$ such that every $F$-tight contraction $T$ of $\ell^2(F(N_*))$ has a tuple $(N_1,\dots,N_m)\in\mathcal T$ with $N_m<N_*$ and $F,N_1,\dots,N_m$-tight unit vectors $v,w$ with $|\langle T^n v,w\rangle|\le 1/F(N_m)$ for $0\le n\le F(N_m)$.
-- source:
--   T. Tao, Finitary consequences of the invariant subspace problem (blog post, 29 June 2010), https://terrytao.wordpress.com/2010/06/29/finitary-consequences-of-the-invariant-subspace-problem/, Conjecture 1 (ISP0) and Conjecture 7 (FISP0): the claimed equivalence ISP0 <=> FISP0

import Mathlib
import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs
open scoped InnerProductSpace ENNReal NNReal

namespace TaoFinitaryISP

theorem isp0_iff_fisp0 : ISP0 ↔ FISP0 := by sorry

end TaoFinitaryISP
