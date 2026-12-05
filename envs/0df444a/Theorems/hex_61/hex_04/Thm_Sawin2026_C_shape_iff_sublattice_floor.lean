-- Prove2me | Theorems.hex_61.hex_04.Thm_Sawin2026_C_shape_iff_sublattice_floor
-- name    : Sawin2026.C_shape_iff_sublattice_floor
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T15:57:45.51776+00:00
-- url     : https://prove2.me/theorems/61049256-8297-5c8a-a48e-bb67336b556f
-- title:
--   Theorem C's shape is a saturated-sublattice covolume floor (global index)
-- statement:
--   Fix $d,r\in\mathbb N$ and $X\in\mathbb R$. The following are equivalent.
--
--   1. For every $n\ge r$, every family $y\in\mathbb Q^{n\times d}$ with $\mathbb Q$-independent rows, and every admissible certificate $u\in\mathbb Z^{n\times n}$ for $y$ ($\det u\neq0$, every row of $uy$ integral),
--   $$X\le \log G(y)+2\log|\det u|.$$
--   2. For every $n\ge r$ and every saturated basis $B\in\mathbb Z^{n\times d}$,
--   $$X\le \log G(B).$$
--
--   Here $G(M)=\det(MM^{\mathsf T})$. Statement 1 has the shape of Theorem C ($V+2I\ge X$ for all large families); statement 2 is a lower bound for the covolumes of saturated sublattices of $\mathbb Z^d$ of rank at least $r$, as observed by Sawin.
--
--   This is the linear-algebra core of Sawin's remark over $\mathbb Q$; it is not Theorem C itself.
-- source:
--   K. Pratt, GRH from A, B, C (note, Dec 2026), https://mathdept.byu.edu/~kpratt/grh_from_abc_high_level_overview.pdf, Section 4, Theorem 4.1, statement C (p. 3); W. Sawin, replies to that note (Dec 2026): the logarithmic index is a lattice index, so C is equivalent to a lower bound on covolumes of saturated sublattices. Special case K = Q, one real embedding, standard dot product.

import Definitions.hex_ed.hex_db.Def_Sawin2026_Defs
open Matrix

namespace Sawin2026

theorem C_shape_iff_sublattice_floor (d r : ℕ) (X : ℝ) :
    (∀ n, r ≤ n → ∀ (y : Matrix (Fin n) (Fin d) ℚ), LinearIndependent ℚ (fun i => y i) →
        ∀ u, Admissible y u → X ≤ Real.log (gram y) + 2 * Real.log |(u.det : ℝ)|) ↔
    (∀ n, r ≤ n → ∀ (B : Matrix (Fin n) (Fin d) ℤ), IsSaturatedBasis B →
        X ≤ Real.log (gram (B.map (Int.cast : ℤ → ℚ)))) := by sorry

end Sawin2026
