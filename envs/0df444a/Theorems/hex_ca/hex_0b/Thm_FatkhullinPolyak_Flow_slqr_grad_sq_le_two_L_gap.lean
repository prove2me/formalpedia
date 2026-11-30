-- Prove2me | Theorems.hex_ca.hex_0b.Thm_FatkhullinPolyak_Flow_slqr_grad_sq_le_two_L_gap
-- name    : FatkhullinPolyak.Flow.slqr_grad_sq_le_two_L_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:40:18.35668+00:00
-- url     : https://prove2.me/theorems/ca0b222e-e628-4f8c-a8b4-25e71582079d
-- title:
--   $\|\nabla f_S(K)\|_F^2\le 2L\,(f_S(K)-f_S(K_*))$ on $\mathcal S_0$
-- statement:
--   Consider state feedback ($C=I$) with $B\neq0$ and $Q,R,\Sigma\succ0$. Let $K_0\in\mathcal S$, let $K_*\in\mathcal S$ be a minimum point of $f_S$ on $\mathcal S$, and let $L>0$ be a Lipschitz constant of $\nabla f_S$ on $\mathcal S_0=\{K\in\mathcal S: f_S(K)\le f_S(K_0)\}$ with respect to the Frobenius norm. Then for every $K\in\mathcal S_0$
--
--   $$\|\nabla f_S(K)\|_F^2\le 2L\,\big(f_S(K)-f_S(K_*)\big).$$
--
--   This is the standard upper bound for $L$-smooth functions, which the paper uses in the exponential estimate (4.3) of Theorem 4.1. Here $f_S$ is defined only on $\mathcal S$, so the bound relies on the fact (proof of Theorem 4.2, Appendix D.2) that the gradient step $K-\frac1L\nabla f_S(K)$ from a point of $\mathcal S_0$ stays in $\mathcal S_0$ and decreases $f_S$ by at least $\frac1{2L}\|\nabla f_S(K)\|_F^2$.
-- source:
--   Fatkhullin, Polyak, Optimizing Static Linear Feedback: Gradient Method, arXiv:2004.09875v2, p. 10, Theorem 4.1 (eq. (4.3)) and p. 18-19, Appendix D.2 (one gradient step with step 1/L stays in S_0)

import Mathlib
import Definitions.hex_f0.hex_7d.Def_FatkhullinPolyak_Flow_LQR

namespace FatkhullinPolyak.Flow

open Matrix

theorem slqr_grad_sq_le_two_L_gap {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C = 1)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (Sig : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hSig : Sig.PosDef) (hB : B ≠ 0)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) (hK₀ : K₀ ∈ stabSet A B C)
    (Kstar : Matrix (Fin m) (Fin n) ℝ) (hKstar : Kstar ∈ stabSet A B C)
    (hopt : ∀ K ∈ stabSet A B C, cost A B C Q R Sig Kstar ≤ cost A B C Q R Sig K)
    (L : ℝ) (hL : 0 < L)
    (hLip : ∀ K ∈ sublevel A B C Q R Sig K₀, ∀ K' ∈ sublevel A B C Q R Sig K₀,
      frobNorm (grad A B C Q R Sig K - grad A B C Q R Sig K') ≤ L * frobNorm (K - K')) :
    ∀ K ∈ sublevel A B C Q R Sig K₀,
      frobNorm (grad A B C Q R Sig K) ^ 2 ≤
        2 * L * (cost A B C Q R Sig K - cost A B C Q R Sig Kstar) := by sorry

end FatkhullinPolyak.Flow
