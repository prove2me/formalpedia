-- Prove2me | Theorems.hex_5c.hex_66.Thm_IDPDilation_integral_polyhedron_dilation_idp
-- name    : IDPDilation.integral_polyhedron_dilation_idp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:55:29.806833+00:00
-- url     : https://prove2.me/theorems/5c66818e-71ab-4bd8-a1dc-97a134229804
-- title:
--   An integral polyhedron $\mathrm{conv}(V)+\mathrm{cone}(R)$ in $\mathbb R^n$ dilated by $c\ge n$ has the IDP
-- statement:
--   Let $V,R\subseteq\mathbb Z^n$ be finite sets of integer points and consider the integral polyhedron
--
--   $$Q=\operatorname{conv}(V)+\operatorname{cone}(R)=\Big\{z+\sum_{r\in R}\mu_r\,r:\ z\in\operatorname{conv}(V),\ \mu_r\ge0\Big\}.$$
--
--   Let $c\ge n$ be an integer. Then $c\cdot Q$ has the integer decomposition property: for every $k\ge0$, every integer point $x\in k\cdot(c\cdot Q)\cap\mathbb Z^n$ is a sum $x=x_1+\dots+x_k$ of $k$ integer points $x_1,\dots,x_k\in c\cdot Q$.
--
--   This is the step in Ligthart's proof of Lemma 8: once the dilated polyhedron $N\cdot\{x\in\mathbb R^n_{\ge0}:Ax=b\}$ is integral, 'an additional dilation with a factor of $n$ yields the IDP [14]', so that $M=n\cdot N$ suffices. By the Minkowski–Weyl theorem an integral pointed polyhedron such as $N\cdot\{x\ge0:Ax=b\}$ has exactly this form, with $V$ its (integral) vertices and $R$ integral generators of its recession cone. The bounded case $R=\emptyset$ is the classical fact on dilations of lattice polytopes (Cox–Little–Schenck, Theorem 2.2.12).
--
--   **Formalization Note** The polyhedron is given in Minkowski–Weyl form, as the pointwise sum of the convex hull of the cast points of $V$ and the set of nonnegative combinations of the cast points of $R$. The IDP is the platform predicate `HasIDP`, and the dilation factor $c$ is a natural number with $n\le c$.
-- source:
--   K. Ligthart, Integer decomposition property and dilations (cited as [Lig26] in Koutecký–Lassota–Ligthart, 4-Block IP is in FPT), proof of Lemma 8: 'the dilated polyhedron P = N·{x in R^n_{>=0} : Ax = b} is integral for any b in Z^m. Now an additional dilation with a factor of n yields the IDP [14]. Therefore, M = n·N ... suffices.' Reference [14]: D. Cox, J. Little, H. Schenck, Toric Varieties, Theorem 2.2.12.

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

open scoped Pointwise

namespace IDPDilation

open FourBlockIP.FPT

theorem integral_polyhedron_dilation_idp {n : ℕ} (V R : Finset (Fin n → ℤ)) (c : ℕ)
    (hc : n ≤ c) :
    HasIDP ((c : ℝ) • (convexHull ℝ (castVec '' (V : Set (Fin n → ℤ))) +
      {y : Fin n → ℝ | ∃ μ : (Fin n → ℤ) → ℝ, (∀ r ∈ R, 0 ≤ μ r) ∧
        y = ∑ r ∈ R, μ r • castVec r})) := by
  sorry

end IDPDilation
