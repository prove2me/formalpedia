-- Prove2me | Theorems.hex_d1.hex_f5.Thm_FatkhullinPolyak_Flow_exists_minimizer
-- name    : FatkhullinPolyak.Flow.exists_minimizer
-- status  : Proved
-- author  : @mikedeng1
-- created : 2026-09-27T12:44:43.205968+00:00
-- url     : https://prove2.me/theorems/d1f5919f-05c0-47b1-9089-c99e3e4c04ed
-- title:
--   Corollary 3.10 — the LQR cost attains its minimum on the stabilizing set
-- statement:
--   Let $A\in\mathbb R^{n\times n}$, $B\in\mathbb R^{n\times m}$ with $B\neq0$, $C\in\mathbb R^{r\times n}$ with $\operatorname{rank} C = r$, and $Q, R, \Sigma\succ0$. Suppose a stabilizing gain $K_0\in\mathcal S$ exists. Then the LQR cost $f(K)=\mathrm{Tr}(X(K)\Sigma)$ has a minimum point on $\mathcal S$:
--   $$\exists\,K_*\in\mathcal S\quad\forall K\in\mathcal S:\quad f(K_*)\le f(K).$$
--
--   This justifies taking an optimal gain $K_*$ as given in Theorems 3.17 and 4.1.
--
--   **Formalization Note** The hypotheses are the standing Assumptions of p. 3 ($K_0\in\mathcal S$; $Q,R,\Sigma\succ0$; $\operatorname{rank}C=r$) and the assumption $B\ne0$ stated on the same page.
-- source:
--   Fatkhullin, Polyak, Optimizing Static Linear Feedback: Gradient Method, arXiv:2004.09875v2, p. 7, Corollary 3.10

import Mathlib
import Definitions.hex_f0.hex_7d.Def_FatkhullinPolyak_Flow_LQR

namespace FatkhullinPolyak.Flow

open Matrix

theorem exists_minimizer {n m r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin r) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (Sig : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hSig : Sig.PosDef) (hC : C.rank = r) (hB : B ≠ 0)
    (K₀ : Matrix (Fin m) (Fin r) ℝ) (hK₀ : K₀ ∈ stabSet A B C) :
    ∃ Kstar ∈ stabSet A B C, ∀ K ∈ stabSet A B C,
      cost A B C Q R Sig Kstar ≤ cost A B C Q R Sig K := by sorry

end FatkhullinPolyak.Flow
