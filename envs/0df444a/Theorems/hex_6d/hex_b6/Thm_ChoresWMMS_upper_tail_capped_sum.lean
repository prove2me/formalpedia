-- Prove2me | Theorems.hex_6d.hex_b6.Thm_ChoresWMMS_upper_tail_capped_sum
-- name    : ChoresWMMS.upper_tail_capped_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:17:18.14496+00:00
-- url     : https://prove2.me/theorems/6db69e6f-3382-58f5-97a3-54bac4ca1325
-- title:
--   $\sum_{p_h>b}\min\{p_h,c\}=E(b)-E(c)+bD(b)$ (Lemma 4.5, eq. (8))
-- statement:
--   This is identity (8) of Lemma 4.5 (upper-tail identities) of Nguyen, Elbassioni and Rothe.
--
--   Let $(p_h)_{h\in M}$ be real prices on a finite set of chores. For a threshold $z$ define the upper-tail functions
--   $$
--   D(z)=\bigl|\{h: p_h>z\}\bigr|,\qquad E(z)=\sum_{h}(p_h-z)^+ ,
--   $$
--   the number of prices above $z$ and the total excess of the prices over $z$. Then for all $b\le c$,
--   $$
--   \sum_{h:\,p_h>b}\min\{p_h,\,c\}=E(b)-E(c)+b\,D(b).
--   $$
--
--   The identity expresses the total of the prices capped at $c$, over the chores whose price exceeds $b$, through the tail functions $E$ and $D$. In the paper it converts the capped packing of Lemma 4.6 into the pointwise inequality $F_s(t)-F_\rho(st)+N_s(t)\le st\,R(t)$.
--
--   **Formalization Note** The paper assumes $0\le b<c$; the identity holds for all real $b\le c$.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', Section 4.1.2, Definition 4.4 and Lemma 4.5, eq. (8), p. 7.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem upper_tail_capped_sum {M : Type} [Fintype M] (p : M → ℝ) (b c : ℝ) (hbc : b ≤ c) :
    ∑ h ∈ univ.filter (fun h => b < p h), min (p h) c
      = ∑ h, max (p h - b) 0 - ∑ h, max (p h - c) 0
        + b * ((univ.filter (fun h => b < p h)).card : ℝ) := by sorry

end ChoresWMMS
