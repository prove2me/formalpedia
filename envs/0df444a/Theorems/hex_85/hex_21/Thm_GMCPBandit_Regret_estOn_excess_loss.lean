-- Prove2me | Theorems.hex_85.hex_21.Thm_GMCPBandit_Regret_estOn_excess_loss
-- name    : GMCPBandit.Regret.estOn_excess_loss
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:21:55.963398+00:00
-- url     : https://prove2.me/theorems/852195b3-f50b-5482-b0b5-396d652da765
-- title:
--   Basic inequality (EC.88) for the 2sWL estimate: empirical excess loss $\le\lambda\|\beta\|_1$
-- statement:
--   Let $S$ be a nonempty finite set of times with samples $(x_s,y_s)$, $s\in S$, whose rewards satisfy $|y_s|\le R_{\max}$. Let $\widehat\beta$ be the 2-step weighted Lasso (2sWL) estimate on these samples, with parameters $\lambda\ge0$ and $a>0$, computed with a selection rule that minimizes the weighted-Lasso objective (3) over the $\ell_1$-ball $B_b=\{\|\beta'\|_1\le b\}$. Then $\|\widehat\beta\|_1\le b$, and for every $\beta_0$ with $\|\beta_0\|_1\le b$,
--
--   $$
--   \sum_{s\in S}f\big(y_s\mid x_s^\top\widehat\beta\big)-\sum_{s\in S}f\big(y_s\mid x_s^\top\beta_0\big)\ \le\ |S|\,\lambda\,\|\beta_0\|_1,
--   $$
--
--   where $f(r\mid\eta)=-\log g(r\mid\eta)$.
--
--   This is the basic inequality (EC.88) of the proof of Lemma EC.7, extended to the second step of the 2sWL procedure. The second-step weights $P'_{a,\lambda}(|\beta_{1,j}|)=\max(0,\lambda-|\beta_{1,j}|/a)$ (or $\lambda$ when $\beta_{1,j}=0$) all lie in $[0,\lambda]$. It needs no curvature or restricted-eigenvalue condition. Combined with a uniform law of large numbers for the loss, it bounds the excess population loss of the random-sample estimate of every decision by roughly $\lambda_1 b$. That is the input to the accuracy of the first-level shortlist in Theorem 1.
--
--   **Formalization Note** The estimate is `estOn`, i.e. `twoStepEst` applied to the samples of `S` listed in increasing time order. The sums over `S` are re-indexed from that list.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. ec26, proof of Lemma EC.7, (EC.88): L(β^lasso) + λ‖β^lasso‖₁ ≤ L(β^true) + λ‖β^true‖₁; p. 12, 2sWL procedure (weights P'_{a,λ} ∈ [0, λ])

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Basic inequality (EC.88)** for the 2sWL estimate on the samples at the times `s ∈ S`. The
estimate lies in `B_b`, and its empirical loss exceeds that of any feasible `β₀` by at most
`|S| λ ‖β₀‖₁`, because every second-step weight lies in `[0, λ]`. -/
theorem estOn_excess_loss {d : ℕ} (g : ℝ → ℝ → ℝ) (Rmax b : ℝ) (sel : WLSelector d)
    (hsel : IsWLSelector g Rmax b sel) (lam a : ℝ) (hlam : 0 ≤ lam) (ha : 0 < a)
    (S : Finset ℕ) (hS : S.Nonempty) (x : ℕ → Fin d → ℝ) (y : ℕ → ℝ)
    (hy : ∀ s ∈ S, y s ∈ Set.Icc (-Rmax) Rmax) (β0 : Fin d → ℝ) (hβ0 : l1 β0 ≤ b) :
    l1 (estOn sel lam a S x y) ≤ b ∧
      ∑ s ∈ S, negLogDens g (y s) (x s ⬝ᵥ estOn sel lam a S x y) -
        ∑ s ∈ S, negLogDens g (y s) (x s ⬝ᵥ β0) ≤ S.card * (lam * l1 β0) := by sorry

end GMCPBandit.Regret
