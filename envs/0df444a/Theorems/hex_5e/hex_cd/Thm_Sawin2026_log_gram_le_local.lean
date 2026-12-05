-- Prove2me | Theorems.hex_5e.hex_cd.Thm_Sawin2026_log_gram_le_local
-- name    : Sawin2026.log_gram_le_local
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T15:57:45.821686+00:00
-- url     : https://prove2.me/theorems/5ecddbfd-322b-53bb-b155-d877fa370b3f
-- title:
--   Index-corrected covolume bounds the saturated covolume (prime-by-prime index)
-- statement:
--   Let $B\in\mathbb Z^{n\times d}$ be a saturated basis, let $A\in\mathbb Q^{n\times n}$ with $\det A\neq0$, put $y=AB$, and let $e:\mathbb N\to\mathbb R$, $\delta\in\mathbb R$ be a local certificate for $y$:
--
--   1. $\sum_{\ell\in U}e(\ell)\le\delta$ for every finite $U\subset\mathbb N$;
--   2. for every prime $\ell$ there is $u_\ell\in\mathbb Q^{n\times n}$ with $e^{-e(\ell)}\le|\det u_\ell|_\ell$ such that every entry of $u_\ell\,y$ is $\ell$-integral.
--
--   Then, with $G(M)=\det(MM^{\mathsf T})$,
--   $$\log G(B)\le\log G(y)+2\delta.$$
--
--   The local certificate has the shape of the logarithmic index `GRHLean.Data.IndexLe` in the Lean proof of GRH, so this is the inequality behind Sawin's reformulation of Theorem C with the index measured prime by prime.
--
--   This is the linear-algebra core of Sawin's remark over $\mathbb Q$; it is not Theorem C itself.
-- source:
--   K. Pratt, GRH from A, B, C (note, Dec 2026), https://mathdept.byu.edu/~kpratt/grh_from_abc_high_level_overview.pdf, Section 4, Theorem 4.1, statement C (p. 3); W. Sawin, replies to that note (Dec 2026): the logarithmic index is a lattice index, so C is equivalent to a lower bound on covolumes of saturated sublattices. Special case K = Q, one real embedding, standard dot product.

import Definitions.hex_ed.hex_db.Def_Sawin2026_Defs
open Matrix

namespace Sawin2026

theorem log_gram_le_local {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ) (hB : IsSaturatedBasis B)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.det ≠ 0) (e : ℕ → ℝ) (δ : ℝ)
    (h : LocalCert (A * B.map (Int.cast : ℤ → ℚ)) e δ) :
    Real.log (gram (B.map (Int.cast : ℤ → ℚ))) ≤
      Real.log (gram (A * B.map (Int.cast : ℤ → ℚ))) + 2 * δ := by sorry

end Sawin2026
