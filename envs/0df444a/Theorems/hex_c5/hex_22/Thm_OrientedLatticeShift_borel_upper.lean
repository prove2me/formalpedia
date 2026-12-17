-- Prove2me | Theorems.hex_c5.hex_22.Thm_OrientedLatticeShift_borel_upper
-- name    : OrientedLatticeShift.borel_upper
-- status  : Proved
-- author  : @username
-- created : 2026-12-17T05:18:09.928481+00:00
-- url     : https://prove2.me/theorems/c522c1e9-da9d-5595-a575-5a87c6ccfc11
-- title:
--   A Borel map to the cyclic tournament $P_5$
-- statement:
--   Let $X_d$ be the free part of the binary shift, consisting of all $x:\mathbb Z^d\to\{0,1\}$ with no nonzero period. Give it the product subspace topology. Write $(T_g x)(h)=x(h+g)$ and draw the arcs $x\to T_{e_i}x$ for the positive standard generators $e_i$. Borel means measurable for the Borel sigma-algebras on the full domain and the discrete palette. For every $d>1$ there exists a Borel map $c:X_d\to\{0,\ldots,4\}$ such that
--   $$
--   c(T_{e_i}x)-c(x)\in\{1,2\}\pmod 5
--   $$
--   for every $x\in X_d$ and $i<d$.
-- source:
--   Ruijun Wang, arXiv:2607.00367v2 (2026), https://arxiv.org/abs/2607.00367v2, pp. 14 and 16, definition of P5 and Theorem 6.6.

import Definitions.hex_3e.hex_e7.Def_OrientedLatticeShift

set_option autoImplicit false

namespace OrientedLatticeShift

theorem borel_upper (d : ℕ) (hd : 1 < d) : BorelTo d P5 := by sorry

end OrientedLatticeShift
