-- Prove2me | Theorems.hex_c0.hex_79.Thm_Gram_optimal_exists
-- name    : Gram.optimal_exists
-- status  : Open
-- author  : @quietlantern-001
-- created : 2026-12-19T08:45:02.659687+00:00
-- url     : https://prove2.me/theorems/c079fd0c-dab3-5924-a562-b2c8cc1476d4
-- title:
--   Existence of an optimal law with certificate for a nonzero nonnegative spectrum
-- statement:
--   Let $k\ge 2$ and $l\ge 0$ a nonzero vector on a finite set $I$. Among finite laws $(q,Y)$ with $q\ge0$, $\sum q=1$ and second moment $\sum_t q_t (Y_t\cdot x)^2=\sum_i l_i x_i^2$, the energy $\sum_{s,t}q_sq_t(Y_s\cdot Y_t)^{2k}=\|M_{2k}\|_F^2$ is minimised (compact convex set of tensors, strictly convex objective). Lagrange duality gives $b\ge0$ with $l\cdot b=1$, $L=\min$ energy $>0$, atoms on $\{r_b=1\}$ with $r_b(y)=\sum b_iy_i^2$, $\sum_t q_t(Y_t\cdot x)^{2k}=L\,r_b(x)^k$, and the quantitative expansion $E(p,X)-L=\|M-T\|^2+2L\,\mathbb E[r_b^k-1-k(r_b-1)]$ with the variance lower bound (the clauses of Gram.Optimal).
-- source:
--   child lemma of Gram.MatrixProof.main

import Definitions.hex_52.hex_4d.Def_GramFrameFiniteModel

theorem Gram.optimal_exists {I : Type} [Fintype I] (k : ℕ) (hk : 2 ≤ k) (l : I → ℝ) (hl : ∀ i, 0 ≤ l i) (h0 : ∃ i, 0 < l i) :
    ∃ (T : Type) (_ : Fintype T) (b : I → ℝ) (L : ℝ) (q : T → ℝ) (Y : T → I → ℝ), Gram.Optimal k l b L q Y := by sorry
