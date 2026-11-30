-- Prove2me | Theorems.hex_c6.hex_4b.Thm_FullHolant_Supplement_lemma_F_6_20_line_one_factor
-- name    : FullHolant.Supplement.lemma_F_6_20_line_one_factor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:09:33.052715+00:00
-- url     : https://prove2.me/theorems/c64b8413-07af-5e85-bd50-1cc701cc1005
-- title:
--   Lemma F.6.20 (Segre ruling step) — a line through two product tensors differing in two factors contains no other product tensor
-- statement:
--   This is the multi-factor form of the step "a line of rank-one tensors varies in at most one factor" in the proof of Lemma F.6.20 (Three matching products on a line).
--
--   Let $k\ge 2$, and let
--   $$A=a_1\otimes a_2\otimes\cdots\otimes a_k,\qquad B=b_1\otimes b_2\otimes\cdots\otimes b_k$$
--   be product tensors in $(\mathbb C^2)^{\otimes k}$ with every factor $a_u,b_u\in\mathbb C^2$ nonzero. Suppose that for two different positions $r\ne t$ the factors are nonproportional:
--   $$\det[a_r\ b_r]\ne 0,\qquad \det[a_t\ b_t]\ne 0 .$$
--   Then for every $s\ne 0$ the tensor $A-s\,B$ on the line through $A$ and $B$ is not a product tensor: there are no $c_1,\dots,c_k\in\mathbb C^2$ with
--   $$A-s\,B=c_1\otimes c_2\otimes\cdots\otimes c_k .$$
--
--   Consequently, if all points of a line through two product tensors are themselves product tensors, the two tensors differ (up to scalars) in at most one factor, and the whole line lies in a single one-factor Segre ruling. This is the conclusion drawn in the first case of Lemma F.6.20, where the three matching products have a common support.
--
--   **Formalization Note.** A tensor in $(\mathbb C^2)^{\otimes k}$ is a function on $\{0,1\}^k$, and a product tensor is $x\mapsto\prod_u c_u(x_u)$. Nonzero factors are stated as `∃ β, a u β ≠ 0`; nonproportionality at $r$ and $t$ is the nonvanishing of the $2\times 2$ determinants.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Lemma F.6.20 and its proof, first case ('A line of rank-one tensors varies in at most one factor: if two factors of two of its points were nonproportional, flattening across one of them would give rank two at a generic third point. This is a single one-factor Segre ruling.'), p.F-44 (PDF p.62).

import Mathlib

set_option autoImplicit false

open Finset

namespace FullHolant.Supplement

theorem lemma_F_6_20_line_one_factor {k : ℕ} (a b : Fin k → Bool → ℂ)
    (ha : ∀ u, ∃ β, a u β ≠ 0) (hb : ∀ u, ∃ β, b u β ≠ 0)
    (r t : Fin k) (hrt : r ≠ t)
    (hdr : a r false * b r true - a r true * b r false ≠ 0)
    (hdt : a t false * b t true - a t true * b t false ≠ 0)
    (s : ℂ) (hs : s ≠ 0) :
    ¬ ∃ c : Fin k → Bool → ℂ, ∀ x : Fin k → Bool,
      (∏ u, a u (x u)) - s * ∏ u, b u (x u) = ∏ u, c u (x u) := by sorry

end FullHolant.Supplement
