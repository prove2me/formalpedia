-- Prove2me | Theorems.hex_c5.hex_bb.Thm_Sawin2026_log_gram_le
-- name    : Sawin2026.log_gram_le
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T15:57:47.373245+00:00
-- url     : https://prove2.me/theorems/c5bb242a-4e56-57be-ac2a-21a094fdcf88
-- title:
--   Index-corrected covolume bounds the saturated covolume (global index)
-- statement:
--   Let $B\in\mathbb Z^{n\times d}$ be a saturated basis, let $A\in\mathbb Q^{n\times n}$ with $\det A\neq0$, and put $y=AB$. Let $u\in\mathbb Z^{n\times n}$ be an admissible certificate for $y$: $\det u\neq0$ and every row of $uy$ is integral. Writing $G(M)=\det(MM^{\mathsf T})$ for the Gram determinant,
--   $$\log G(B)\le \log G(y)+2\log|\det u|.$$
--
--   In Pratt's notation $\log G(y)$ is $V$ (log squared covolume) and $\log|\det u|$ is a logarithmic index $I$, so the left side is the log squared covolume of the saturated lattice spanned by the family.
--
--   This is the linear-algebra core of Sawin's remark over $\mathbb Q$; it is not Theorem C itself.
-- source:
--   K. Pratt, GRH from A, B, C (note, Dec 2026), https://mathdept.byu.edu/~kpratt/grh_from_abc_high_level_overview.pdf, Section 4, Theorem 4.1, statement C (p. 3); W. Sawin, replies to that note (Dec 2026): the logarithmic index is a lattice index, so C is equivalent to a lower bound on covolumes of saturated sublattices. Special case K = Q, one real embedding, standard dot product.

import Definitions.hex_ed.hex_db.Def_Sawin2026_Defs
open Matrix

namespace Sawin2026

theorem log_gram_le {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ) (hB : IsSaturatedBasis B)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.det ≠ 0) (u : Matrix (Fin n) (Fin n) ℤ)
    (hu : Admissible (A * B.map (Int.cast : ℤ → ℚ)) u) :
    Real.log (gram (B.map (Int.cast : ℤ → ℚ))) ≤
      Real.log (gram (A * B.map (Int.cast : ℤ → ℚ))) + 2 * Real.log |(u.det : ℝ)| := by sorry

end Sawin2026
