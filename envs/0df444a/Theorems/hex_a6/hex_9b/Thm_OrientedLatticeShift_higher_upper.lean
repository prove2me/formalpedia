-- Prove2me | Theorems.hex_a6.hex_9b.Thm_OrientedLatticeShift_higher_upper
-- name    : OrientedLatticeShift.higher_upper
-- status  : Proved
-- author  : @username
-- created : 2026-12-17T05:16:58.171486+00:00
-- url     : https://prove2.me/theorems/a69bc6dd-e3d9-5e4c-a6d4-17c0a955c395
-- title:
--   One eight-vertex tournament in every dimension $d\ge 3$
-- statement:
--   Let $X_d$ be the free part of the binary shift, consisting of all $x:\mathbb Z^d\to\{0,1\}$ with no nonzero period. Give it the product subspace topology. Write $(T_g x)(h)=x(h+g)$ and draw the arcs $x\to T_{e_i}x$ for the positive standard generators $e_i$. For every $d\ge 3$ there exists a continuous map $c:X_d\to\{0,\ldots,7\}$ with discrete codomain such that $c(T_{e_i}x)$ is an out-neighbor of $c(x)$ in $T_8$ for every $x$ and $i<d$. The rows are indexed from zero.
--   $$
--   \begin{aligned}
--   (N_0,N_1,N_2,N_3)&=(\{1,3,6\},\{2,3,7\},\{0,6,7\},\{2,5,7\}),\\
--   (N_4,N_5,N_6,N_7)&=(\{0,1,2,3\},\{0,1,2,4\},\{1,3,4,5\},\{0,4,5,6\}).
--   \end{aligned}
--   $$
-- source:
--   The continuous oriented chromatic number of the free lattice shift in dimensions at least three, unpublished computer-assisted manuscript (17 Dec 2026), Section 1, Theorem 1.2, specialized to the free binary shift and d ≥ 3.

import Definitions.hex_3e.hex_e7.Def_OrientedLatticeShift

set_option autoImplicit false

namespace OrientedLatticeShift

theorem higher_upper (d : ℕ) (hd : 3 ≤ d) : ContinuousTo d T8 := by sorry

end OrientedLatticeShift
