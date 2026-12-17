-- Prove2me | Theorems.hex_d4.hex_52.Thm_OrientedLatticeShift_plane_upper
-- name    : OrientedLatticeShift.plane_upper
-- status  : Proved
-- author  : @username
-- created : 2026-12-17T05:12:55.737893+00:00
-- url     : https://prove2.me/theorems/d452e679-853e-5938-9b10-74a58ee3ae80
-- title:
--   A continuous map from the planar shift to $R_7$
-- statement:
--   Let $X_d$ be the free part of the binary shift, consisting of all $x:\mathbb Z^d\to\{0,1\}$ with no nonzero period. Give it the product subspace topology. Write $(T_g x)(h)=x(h+g)$ and draw the arcs $x\to T_{e_i}x$ for the positive standard generators $e_i$. For $d=2$ there exists a continuous map $c:X_2\to\{0,\ldots,6\}$ with discrete codomain such that $c(T_{e_i}x)$ is an out-neighbor of $c(x)$ in $R_7$ for every $x$ and $i<2$. In order from vertex $0$ the out-neighbor sets are
--   $$
--   (\{1,3,6\},\{2,5\},\{0,4,6\},\{1,2,4,6\},\{0,1,5\},\{0,2,3\},\{1,4,5\}).
--   $$
-- source:
--   Ruijun Wang, arXiv:2607.00367v2 (2026), https://arxiv.org/abs/2607.00367v2, p. 13, Section 5, the continuous consequence of Proposition 5.1 via Theorem 2.1.

import Definitions.hex_3e.hex_e7.Def_OrientedLatticeShift

set_option autoImplicit false

namespace OrientedLatticeShift

theorem plane_upper : ContinuousTo 2 R7 := by sorry

end OrientedLatticeShift
