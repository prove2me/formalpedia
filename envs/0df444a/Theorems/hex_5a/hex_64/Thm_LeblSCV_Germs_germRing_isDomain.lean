-- Prove2me | Theorems.hex_5a.hex_64.Thm_LeblSCV_Germs_germRing_isDomain
-- name    : LeblSCV.Germs.germRing_isDomain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T10:06:50.366016+00:00
-- url     : https://prove2.me/theorems/5a6405d2-87db-40cb-97e2-be43887b1312
-- title:
--   Exercise 6.1.3(a) — $\mathcal O_p$ is an integral domain
-- statement:
--   For every $n$ and every point $p\in\mathbb C^n$, the ring $\mathcal O_p={}_n\mathcal O_p$ of germs at $p$ of holomorphic functions is an integral domain: $1\neq 0$ in $\mathcal O_p$, and if $f,g\in\mathcal O_p$ satisfy
--   $$fg=0\quad\text{in }\mathcal O_p,$$
--   then $f=0$ or $g=0$.
--
--   In terms of representatives: if $f$ and $g$ are holomorphic near $p$ and $fg$ vanishes identically on a neighborhood of $p$, then $f$ or $g$ vanishes identically on a neighborhood of $p$. This is the integral-domain part of Theorem 6.4.2 ($\mathcal O_p$ is a UFD).
--
--   **Formalization Note.** $\mathcal O_p$ is `GermRing n p` from the definition `LeblSCV_Germs_holomorphicGerms`; the statement produces Mathlib's `IsDomain` structure.
-- source:
--   J. Lebl, Tasty Bits of Several Complex Variables, version 4.4 (2026), https://www.jirka.org/scv/scv.pdf, Chapter 6, Exercise 6.1.3 a), p. 168 (O_p is an integral domain); used in Theorem 6.4.2, p. 182.

import Mathlib
import Definitions.hex_26.hex_45.Def_LeblSCV_Germs_holomorphicGerms

namespace LeblSCV.Germs

theorem germRing_isDomain (n : ℕ) (p : Fin n → ℂ) : IsDomain (GermRing n p) := by sorry

end LeblSCV.Germs
