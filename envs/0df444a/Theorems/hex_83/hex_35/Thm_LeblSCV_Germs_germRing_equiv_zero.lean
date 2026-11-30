-- Prove2me | Theorems.hex_83.hex_35.Thm_LeblSCV_Germs_germRing_equiv_zero
-- name    : LeblSCV.Germs.germRing_equiv_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T10:06:50.687997+00:00
-- url     : https://prove2.me/theorems/8335a06c-ab6b-4aa9-a2ea-a2bebc0fc9f0
-- title:
--   Translation identifies $\mathcal O_p$ with $\mathcal O_0$
-- statement:
--   For every $n$ and every $p\in\mathbb C^n$, the rings $\mathcal O_p$ and $\mathcal O_0$ of germs of holomorphic functions at $p$ and at the origin are isomorphic; an isomorphism is given by translation,
--   $$(f,p)\longmapsto \big(z\mapsto f(z+p),\,0\big).$$
--
--   This justifies the reduction "assume $p=0$" at the start of the proofs of Theorems 6.4.1 and 6.4.2.
--
--   **Formalization Note.** The statement asserts the existence of a ring isomorphism `GermRing n p ≃+* GermRing n 0`.
-- source:
--   J. Lebl, Tasty Bits of Several Complex Variables, version 4.4 (2026), https://www.jirka.org/scv/scv.pdf, Chapter 6, proofs of Theorem 6.4.1 (p. 181) and Theorem 6.4.2 (p. 182): "assume p = 0".

import Mathlib
import Definitions.hex_26.hex_45.Def_LeblSCV_Germs_holomorphicGerms

namespace LeblSCV.Germs

theorem germRing_equiv_zero (n : ℕ) (p : Fin n → ℂ) :
    Nonempty (GermRing n p ≃+* GermRing n 0) := by sorry

end LeblSCV.Germs
