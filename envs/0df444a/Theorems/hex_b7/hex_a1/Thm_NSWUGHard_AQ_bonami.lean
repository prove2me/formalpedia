-- Prove2me | Theorems.hex_b7.hex_a1.Thm_NSWUGHard_AQ_bonami
-- name    : NSWUGHard.AQ.bonami
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:13:51.22682+00:00
-- url     : https://prove2.me/theorems/b7a1edcd-b7f1-526d-b53e-cbb81b13d659
-- title:
--   Bonami's lemma on $\{0,\dots,q\}^R$
-- statement:
--   Let $q,R,D\ge0$ and let $h=\sum_{j\in\iota}g_j$ be a finite sum of functions $g_j:\{0,1,\dots,q\}^R\to\mathbb R$, where each $g_j$ depends only on a set $S_j\subseteq[R]$ of at most $D$ coordinates. With $\mathbb E$ the expectation under the uniform measure on $\{0,\dots,q\}^R$,
--
--   $$\mathbb E[h^4]\le\big(16(q+1)\big)^D\,\big(\mathbb E[h^2]\big)^2.$$
--
--   This $(2,4)$-hypercontractive estimate for low-degree functions on a product of $(q+1)$-point spaces is the hypercontractivity input of the invariance principle behind Theorem 2.6 (Mossel), used for general $q$ in Appendix A.
-- source:
--   O'Donnell, Analysis of Boolean Functions, Sec. 9.3 and 10.3 (Bonami lemma for general product spaces); used for arXiv:2605.27098v2 (Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture), Theorem 2.6, p. 9 and Appendix A, Theorem A.1, p. 26

import Mathlib
import Definitions.hex_b9.hex_e8.Def_NSWUGHard_MS

noncomputable section
open Classical

namespace NSWUGHard.AQ

/-- Bonami's lemma on `[q]_0^R`: a sum of `D`-juntas `h` satisfies
`E[h⁴] ≤ (16(q+1))^D (E[h²])²`. -/
theorem bonami {q R : ℕ} (D : ℕ) {ι : Type} [Fintype ι] (S : ι → Finset (Fin R))
    (g : ι → Cube q R → ℝ) (hg : ∀ j, MS.IsJunta (S j) (g j)) (hS : ∀ j, (S j).card ≤ D) :
    cubeExp (q := q) (fun y => (∑ j, g j y) ^ 4) ≤
      (16 * ((q : ℝ) + 1)) ^ D * cubeExp (q := q) (fun y => (∑ j, g j y) ^ 2) ^ 2 := by sorry

end NSWUGHard.AQ
