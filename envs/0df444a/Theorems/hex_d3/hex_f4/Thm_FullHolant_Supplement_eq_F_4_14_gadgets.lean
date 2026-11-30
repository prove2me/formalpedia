-- Prove2me | Theorems.hex_d3.hex_f4.Thm_FullHolant_Supplement_eq_F_4_14_gadgets
-- name    : FullHolant.Supplement.eq_F_4_14_gadgets
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:12:59.519229+00:00
-- url     : https://prove2.me/theorems/d3f4a239-9c49-5e0b-b1a6-70758c61eae2
-- title:
--   Lemma F.4.14 (gadget identities) — from a quaternary EO CP signature to $\Delta\otimes\Delta$
-- statement:
--   Let $p, q \in \mathbb{C}$, and let
--
--   $$D = p\,\delta_{0101} + q\,\delta_{1010}, \qquad E = (\neq_4) = \delta_{0011} + \delta_{1100}$$
--
--   be quaternary signatures. An $X$-edge joining two variables $u, v$ forces $v = 1 - u$. The following gadget values hold.
--
--   1. Joining the last two variables of two copies of $D$ through $X$-edges gives
--   $$Q(x_1,x_2,y_1,y_2) = \sum_{u,v \in \{0,1\}} D(x_1,x_2,u,v)\, D(y_1,y_2,1-u,1-v),$$
--   which in the output order $(x_1, y_2, x_2, y_1)$ equals $pq\,(\neq_4)$.
--   2. Joining the fourth variables of $E(a_1,a_2,a_3,u)$ and $E(b_1,b_2,b_3,v)$ through $X(u,v)$ gives, in the output order $(a_1,a_2,b_3,a_3,b_1,b_2)$, the six-ary generalized disequality
--   $$\delta_{000111} + \delta_{111000}.$$
--   3. Attaching a $\Delta$-vertex, i.e. pinning $a_1 = 1$ and $a_3 = 0$, selects the string $111000$. In the remaining order $(b_1, a_2, b_2, b_3)$ the output is $\delta_{0101} = \Delta \otimes \Delta$.
--
--   These identities realize $(\neq_4)$ and then $\Delta\otimes\Delta$ from a quaternary EO CP signature. Lemma F.4.14 uses them to obtain a nonzero unary signature.
--
--   **Formalization Note.** Signatures are written as functions of their Boolean arguments, and $1-u$ is `!u`. Item 3 multiplies the six-ary output by the indicator of $a_1 = 1$ and $a_3 = 0$ and sums over $a_1, a_3$. This is the effect of attaching the $\Delta_0$- and $\Delta_1$-variables of a $\Delta$-vertex through $X$-edges.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.4.14, first paragraph (the displayed Q, the six-ary generalized disequality, and the Δ-pinning to δ_0101), p.F-20 (PDF p.38).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

/-- **Gadget identities in the proof of Lemma F.4.14.** `D = p δ_0101 + q δ_1010`; two copies joined
on their last two variables through `X`-edges give `pq (≠4)`; two copies of `(≠4)` joined on their
fourth variables give `δ_000111 + δ_111000`; pinning by a `Δ`-vertex selects `δ_0101`. -/
theorem eq_F_4_14_gadgets (p q : ℂ) (D E : Bool → Bool → Bool → Bool → ℂ)
    (hD : ∀ a b c d, D a b c d =
      if (a, b, c, d) = (false, true, false, true) then p
      else if (a, b, c, d) = (true, false, true, false) then q else 0)
    (hE : ∀ a b c d, E a b c d =
      if (a, b, c, d) = (false, false, true, true) ∨ (a, b, c, d) = (true, true, false, false)
      then 1 else 0) :
    (∀ x1 x2 y1 y2 : Bool, ∑ u : Bool, ∑ v : Bool, D x1 x2 u v * D y1 y2 (!u) (!v) =
      if (x1, y2, x2, y1) = (false, false, true, true) ∨ (x1, y2, x2, y1) = (true, true, false, false)
      then p * q else 0) ∧
    (∀ a1 a2 a3 b1 b2 b3 : Bool, ∑ u : Bool, E a1 a2 a3 u * E b1 b2 b3 (!u) =
      if (a1, a2, b3, a3, b1, b2) = (false, false, false, true, true, true) ∨
          (a1, a2, b3, a3, b1, b2) = (true, true, true, false, false, false) then 1 else 0) ∧
    (∀ a2 b1 b2 b3 : Bool,
      ∑ a1 : Bool, ∑ a3 : Bool, (if a1 = true then (1 : ℂ) else 0) * (if a3 = false then 1 else 0) *
        ∑ u : Bool, E a1 a2 a3 u * E b1 b2 b3 (!u) =
      if (b1, a2, b2, b3) = (false, true, false, true) then 1 else 0) := by sorry

end FullHolant.Supplement
