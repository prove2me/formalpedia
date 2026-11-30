-- Prove2me | Theorems.hex_64.hex_92.Thm_LeblSCV_Germs_germRing_wfDvdMonoid
-- name    : LeblSCV.Germs.germRing_wfDvdMonoid
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T10:06:54.663238+00:00
-- url     : https://prove2.me/theorems/64925480-2f96-4a63-a1f6-6201b5c46db4
-- title:
--   Strict divisibility in $\mathcal O_p$ is well founded
-- statement:
--   For every $n$ and every $p\in\mathbb C^n$, there is no infinite sequence $f_1,f_2,f_3,\dots$ in $\mathcal O_p$ in which each $f_{k+1}$ is a strict divisor of $f_k$, that is,
--   $$f_k=f_{k+1}\,g_k\qquad\text{with } f_{k+1}\neq 0 \text{ and } g_k \text{ not a unit of } \mathcal O_p .$$
--
--   Consequently every nonzero nonunit of $\mathcal O_p$ is a product of irreducible elements: this is the existence half of the unique factorization asserted in Theorem 6.4.2.
--
--   **Formalization Note.** Mathlib's `WfDvdMonoid` says that the relation `DvdNotUnit` (strict divisibility as above) is well founded on `GermRing n p`.
-- source:
--   J. Lebl, Tasty Bits of Several Complex Variables, version 4.4 (2026), https://www.jirka.org/scv/scv.pdf, Chapter 6, Theorem 6.4.2, p. 182 (existence of a factorization of every nonzero nonunit of O_p into irreducibles); it also follows from Theorem 6.4.1 (O_p is Noetherian), p. 181.

import Mathlib
import Definitions.hex_26.hex_45.Def_LeblSCV_Germs_holomorphicGerms

namespace LeblSCV.Germs

theorem germRing_wfDvdMonoid (n : ℕ) (p : Fin n → ℂ) : WfDvdMonoid (GermRing n p) := by sorry

end LeblSCV.Germs
