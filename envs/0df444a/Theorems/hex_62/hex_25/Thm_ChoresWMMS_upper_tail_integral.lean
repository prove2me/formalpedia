-- Prove2me | Theorems.hex_62.hex_25.Thm_ChoresWMMS_upper_tail_integral
-- name    : ChoresWMMS.upper_tail_integral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:24:41.394081+00:00
-- url     : https://prove2.me/theorems/62259e92-c05b-553e-b50a-df3d0693def3
-- title:
--   $E(x)-E(y)=\int_x^y D(z)\,dz$ (Lemma 4.5, eq. (7))
-- statement:
--   This is identity (7) of Lemma 4.5 (upper-tail identities) of Nguyen, Elbassioni and Rothe.
--
--   Let $(p_h)_{h\in M}$ be real prices on a finite set of chores, and let
--   $$
--   E(z)=\sum_h(p_h-z)^+,\qquad D(z)=\bigl|\{h:p_h>z\}\bigr|
--   $$
--   be the total excess over $z$ and the number of prices above $z$. Then for all real $x,y$, with the oriented integral when $x>y$,
--   $$
--   E(x)-E(y)=\int_x^y D(z)\,dz .
--   $$
--
--   So $E$ is an antiderivative of $-D$; in particular $E(z)=\int_z^\infty D(u)\,du$. In the paper the identity converts the scale difference $F_s-F_\rho$ of the tail functions into the integral $-\int_\rho^s J(q)\,dq/q$ (eq. (15)) when the pointwise inequality (13) is integrated over all scales.
--
--   **Formalization Note** The integral is Mathlib's oriented interval integral `∫ z in x..y`. The paper states the identity for $x,y\ge0$; it holds for all real $x,y$.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', Section 4.1.2, Definition 4.4 and Lemma 4.5, eq. (7), p. 7.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem upper_tail_integral {M : Type} [Fintype M] (p : M → ℝ) (x y : ℝ) :
    ∑ h, max (p h - x) 0 - ∑ h, max (p h - y) 0
      = ∫ z in x..y, ((univ.filter (fun h => z < p h)).card : ℝ) := by sorry

end ChoresWMMS
