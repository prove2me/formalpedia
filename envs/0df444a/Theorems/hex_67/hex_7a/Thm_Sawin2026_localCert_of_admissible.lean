-- Prove2me | Theorems.hex_67.hex_7a.Thm_Sawin2026_localCert_of_admissible
-- name    : Sawin2026.localCert_of_admissible
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T15:57:48.003299+00:00
-- url     : https://prove2.me/theorems/677adc45-5e41-54d3-9243-c3f80b22a35a
-- title:
--   A global index certificate is a prime-by-prime certificate
-- statement:
--   Let $y\in\mathbb Q^{n\times d}$ and let $u\in\mathbb Z^{n\times n}$ be admissible for $y$ ($\det u\neq0$ and every row of $uy$ integral). Define the costs $e(\ell)=v_\ell(|\det u|)\log\ell$, where $v_\ell$ is the exponent of $\ell$ in the prime factorization (and $e(\ell)=0$ for $\ell$ not prime). Then $(e,\log|\det u|)$ is a local certificate for $y$:
--   $$\sum_{\ell\in U}e(\ell)\le\log|\det u|\ \text{for every finite }U,$$
--   and at every prime $\ell$ the matrix $u$ itself satisfies $e^{-e(\ell)}\le|\det u|_\ell$ and makes $uy$ $\ell$-integral.
--
--   So the prime-by-prime index never exceeds the global index, and the prime-by-prime results contain the global ones.
--
--   This is the linear-algebra core of Sawin's remark over $\mathbb Q$; it is not Theorem C itself.
-- source:
--   K. Pratt, GRH from A, B, C (note, Dec 2026), https://mathdept.byu.edu/~kpratt/grh_from_abc_high_level_overview.pdf, Section 4, Theorem 4.1, statement C (p. 3); W. Sawin, replies to that note (Dec 2026): the logarithmic index is a lattice index, so C is equivalent to a lower bound on covolumes of saturated sublattices. Special case K = Q, one real embedding, standard dot product.

import Definitions.hex_ed.hex_db.Def_Sawin2026_Defs
open Matrix

namespace Sawin2026

theorem localCert_of_admissible {n d : ℕ} (y : Matrix (Fin n) (Fin d) ℚ) (u : Matrix (Fin n) (Fin n) ℤ)
    (hu : Admissible y u) :
    LocalCert y (globalCost u) (Real.log |(u.det : ℝ)|) := by sorry

end Sawin2026
