-- Prove2me | Theorems.hex_a3.hex_9d.Thm_FoxmanQFT_lemma_A_4
-- name    : FoxmanQFT.lemma_A_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:14.10869+00:00
-- url     : https://prove2.me/theorems/a39d7273-cdd1-53e5-aeeb-e4c4c93063e6
-- title:
--   Lemma A.4 — comparing Gram matrices of two inner products
-- statement:
--   Let $\langle\cdot,\cdot\rangle_g$ and $\langle\cdot,\cdot\rangle_h$ be inner products on $\mathbb C^d$ and $B$, $C$ two bases, with Gram matrices $G_g(B)=G_h(C)=I$. If for some $c>0$ and $\varepsilon<1$
--   $$\|G_h(B)/c-I\|_\infty\le\varepsilon\qquad\text{(A.8)}$$
--   then
--   $$\|c\,G_g(C)-I\|_\infty\le\frac{\varepsilon}{1-\varepsilon}.\qquad\text{(A.9)}$$
--   This is the comparison that turns the Schur-inner-product estimates of Section 4 into the niceness of the diagram algebras (Corollary 4.23).
--
--   Differences from the source:
--   - encoding: two inner products and two bases of ℂ^d → matrices M_g, M_h (⟨u,v⟩ = u†Mv) and matrices B, C whose columns are the basis vectors, with Gram matrix B†MB; reason: the hypotheses G_g(B) = G_h(C) = I force B, C invertible and M_g, M_h positive definite, so these are exactly inner products with the given bases
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Lemma A.4, p. 53

import Definitions.hex_f3.hex_f6.Def_SemisimpleQFT_Fourier

namespace FoxmanQFT

open Matrix

/-- Lemma A.4 (arXiv:2605.05337v2, p. 53). Let `⟨u, v⟩_g = u† M_g v` and `⟨u, v⟩_h = u† M_h v` be
two inner products on `ℂ^d` and let the columns of `B` and `C` be two bases, so that the Gram
matrices are `G_g(B) = B† M_g B` etc. If `G_g(B) = G_h(C) = I` and, for some `c > 0`,
`‖G_h(B)/c - I‖_∞ ≤ ε` (A.8) with `ε < 1`, then `‖c G_g(C) - I‖_∞ ≤ ε/(1-ε)` (A.9). -/
theorem lemma_A_4 {ι : Type*} [Fintype ι] [DecidableEq ι] (Mg Mh Bm Cm : Matrix ι ι ℂ) (c ε : ℝ)
    (hBg : Bmᴴ * Mg * Bm = 1) (hCh : Cmᴴ * Mh * Cm = 1) (hc : 0 < c)
    (hA8 : QAlgorithms.specNorm (((1 / c : ℝ) : ℂ) • (Bmᴴ * Mh * Bm) - 1) ≤ ε) (hε : ε < 1) :
    QAlgorithms.specNorm (((c : ℝ) : ℂ) • (Cmᴴ * Mg * Cm) - 1) ≤ ε / (1 - ε) := by sorry

end FoxmanQFT
