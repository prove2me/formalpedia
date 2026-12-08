-- Prove2me | Theorems.hex_61.hex_93.Thm_TrotterError_proposition_B_3
-- name    : TrotterError.proposition_B_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:58:53.621436+00:00
-- url     : https://prove2.me/theorems/6193960e-1f09-5697-8188-19e17456ff75
-- title:
--   Proposition B.3 — rules of order conditions: addition, multiplication, differentiation, integration, exponentiation
-- statement:
--   Let $F,G:\mathbb R\to\mathbb C^{\iota\times\iota}$ be infinitely differentiable and $p,q\in\mathbb N$; $X(\tau)=O(\tau^p)$ means $\|X(\tau)\|\le c|\tau|^p$ for $|\tau|\le t_0$, some $c,t_0>0$. Then: (1) if $F=O(\tau^p)$ and $G=O(\tau^q)$ then $F+G=O(\tau^{\min(p,q)})$; (2) under the same hypotheses $FG=O(\tau^{p+q})$; (3) $F=O(\tau^{p+1})$ iff $F(0)=0$ and $F'=O(\tau^p)$; (4) $F=O(\tau^p)$ iff $\int_0^tF(\tau)d\tau=O(t^{p+1})$; (5) for the evolutions $U,V$ with $U(0)=V(0)=I$, $U'=FU$, $V'=GV$ (i.e. $U(t)=\exp_{\mathcal T}(\int_0^tF)$, $V(t)=\exp_{\mathcal T}(\int_0^tG)$): $F-G=O(\tau^p)$ iff $U-V=O(t^{p+1})$.
--
--   Differences from the source:
--   - encoding: operators on a finite-dimensional Hilbert space, spectral norm → complex square matrices `Op ι = Matrix ι ι ℂ` over a finite index type, Mathlib's L2 operator norm (`Matrix.Norms.L2Operator`); summands, stages and other indices 0-based (`Fin Γ`); reason: Section 2.1 (p. 9) fixes exactly this setting; 0-based indices are a relabelling
--   - encoding: time-ordered exponential exp_T(∫_0^t dτ G(τ)) → the evolution U with U(0) = I and U'(τ) = G(τ)U(τ) for all τ ∈ ℝ (`IsTimeOrderedEvolution`, `expT` = the chosen such U); reason: the paper's own definition (Section 2.2, p. 10); for continuous G the evolution exists and is unique
--   - encoding: infinitely differentiable → `ContDiff ℝ (⊤ : ℕ∞)` (C^∞); reason: Mathlib's notation for smooth; ⊤ in ℕ∞ is C^∞, not analytic
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, Proposition B.3, p. 49

import Definitions.hex_a9.hex_6f.Def_TrotterError_Basic

open scoped Matrix.Norms.L2Operator

namespace TrotterError

/-- **Proposition B.3** (Rules of order conditions), arXiv:1912.08854v3, p. 49. Let `F, G` be
infinitely differentiable operator-valued functions on `ℝ` and `p, q` nonnegative integers
(`X = O(τ^p)` is the order condition of Section 3.3 as `τ → 0`):
1. (addition) `F = O(τ^p)`, `G = O(τ^q)` ⇒ `F + G = O(τ^{min(p,q)})`;
2. (multiplication) `F = O(τ^p)`, `G = O(τ^q)` ⇒ `F G = O(τ^{p+q})`;
3. (differentiation) `F = O(τ^{p+1})` iff `F(0) = 0` and `F' = O(τ^p)`;
4. (integration) `F = O(τ^p)` iff `∫_0^t dτ F(τ) = O(t^{p+1})`;
5. (exponentiation) `F = G + O(τ^p)` iff `exp_T(∫_0^t F) = exp_T(∫_0^t G) + O(t^{p+1})`, where
   `exp_T(∫_0^t F)` is the evolution `U` with `U(0) = I`, `U' = F U` (and `V` likewise for `G`). -/
theorem proposition_B_3 {ι : Type} [Fintype ι] [DecidableEq ι] (F G : ℝ → Op ι)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (p q : ℕ) :
    (OrderCond F p → OrderCond G q → OrderCond (fun τ => F τ + G τ) (min p q)) ∧
      (OrderCond F p → OrderCond G q → OrderCond (fun τ => F τ * G τ) (p + q)) ∧
      (OrderCond F (p + 1) ↔ F 0 = 0 ∧ OrderCond (deriv F) p) ∧
      (OrderCond F p ↔ OrderCond (fun t => ∫ τ in (0 : ℝ)..t, F τ) (p + 1)) ∧
      (∀ U V : ℝ → Op ι, IsTimeOrderedEvolution F U → IsTimeOrderedEvolution G V →
        (OrderCond (fun τ => F τ - G τ) p ↔ OrderCond (fun t => U t - V t) (p + 1))) := by sorry

end TrotterError
