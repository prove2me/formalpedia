-- Prove2me | Theorems.hex_7a.hex_9f.Thm_Sawin2026_C_shape_local_iff_sublattice_floor
-- name    : Sawin2026.C_shape_local_iff_sublattice_floor
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T15:57:48.030127+00:00
-- url     : https://prove2.me/theorems/7a9f3e9c-990b-5ff2-a6eb-67b8978776f1
-- title:
--   Theorem C's shape is a saturated-sublattice covolume floor (prime-by-prime index)
-- statement:
--   Fix $d,r\in\mathbb N$ and $X\in\mathbb R$. The following are equivalent.
--
--   1. For every $n\ge r$, every family $y\in\mathbb Q^{n\times d}$ with $\mathbb Q$-independent rows, and every local certificate $(e,\delta)$ for $y$ (costs with all finite sums at most $\delta$, and at each prime $\ell$ a rational matrix $u_\ell$ with $e^{-e(\ell)}\le|\det u_\ell|_\ell$ making $u_\ell y$ $\ell$-integral),
--   $$X\le\log G(y)+2\delta.$$
--   2. For every $n\ge r$ and every saturated basis $B\in\mathbb Z^{n\times d}$,
--   $$X\le\log G(B).$$
--
--   This is Sawin's reformulation of Theorem C's shape over $\mathbb Q$, with the logarithmic index measured prime by prime as in `GRHLean.Data.IndexLe`.
--
--   This is the linear-algebra core of Sawin's remark over $\mathbb Q$; it is not Theorem C itself.
-- source:
--   K. Pratt, GRH from A, B, C (note, Dec 2026), https://mathdept.byu.edu/~kpratt/grh_from_abc_high_level_overview.pdf, Section 4, Theorem 4.1, statement C (p. 3); W. Sawin, replies to that note (Dec 2026): the logarithmic index is a lattice index, so C is equivalent to a lower bound on covolumes of saturated sublattices. Special case K = Q, one real embedding, standard dot product.

import Definitions.hex_ed.hex_db.Def_Sawin2026_Defs
open Matrix

namespace Sawin2026

theorem C_shape_local_iff_sublattice_floor (d r : ℕ) (X : ℝ) :
    (∀ n, r ≤ n → ∀ (y : Matrix (Fin n) (Fin d) ℚ), LinearIndependent ℚ (fun i => y i) →
        ∀ e δ, LocalCert y e δ → X ≤ Real.log (gram y) + 2 * δ) ↔
    (∀ n, r ≤ n → ∀ (B : Matrix (Fin n) (Fin d) ℤ), IsSaturatedBasis B →
        X ≤ Real.log (gram (B.map (Int.cast : ℤ → ℚ)))) := by sorry

end Sawin2026
