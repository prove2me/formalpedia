-- Prove2me | Theorems.hex_4e.hex_de.Thm_StochGameMemory_discValue_spec
-- name    : StochGameMemory.discValue_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:22:47.206368+00:00
-- url     : https://prove2.me/theorems/4edeb6c7-a893-540e-a311-f7819ef8a126
-- title:
--   Shapley: $v_\lambda$ is the unique fixed point, with optimal stationary strategies
-- statement:
--   Let $\Gamma=(Z,I,J,r,p)$ be a finite stochastic game with nonempty state and action sets, and let $0<\lambda\le 1$. Write $v_\lambda$ for `discValue Γ λ`. Then:
--
--   1. $v_\lambda$ is a fixed point of the Shapley operator: for every state $z$, $v_\lambda(z)$ is the value of the matrix game with entries
--   $$\lambda\, r(z,i,j)+(1-\lambda)\sum_{z'}p(z'\mid z,i,j)\,v_\lambda(z');$$
--   2. it is the only fixed point;
--   3. Player 1 has a stationary strategy $x:Z\to\Delta(I)$ that is optimal in the $\lambda$-discounted game, i.e. guarantees at least $v_\lambda(z)$ in every local game against every column;
--   4. if $c\le r$ everywhere then $c\le v_\lambda$, and if $r\le c$ everywhere then $v_\lambda\le c$.
--
--   This packages Shapley's theorem in the form used by the analysis of Section 4.
-- source:
--   Hansen, Ibsen-Jensen, Neyman, Stochastic Games with Limited Public Memory, arXiv:2505.02623v1, Section 4, p. 10 (PDF 11), citing Shapley (1953); used throughout Section 4

import Mathlib
import Definitions.hex_78.hex_10.Def_StochGameMemory_Game

namespace StochGameMemory

/-- Shapley's theorem for `discValue`: for `0 < λ ≤ 1`, `v_λ = discValue Γ λ` is a fixed point of
the Shapley operator, it is the only one, Player 1 has an optimal stationary strategy, and `v_λ`
lies between the minimal and the maximal stage payoff. -/
theorem discValue_spec
    {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z] [Nonempty I] [Nonempty J]
    (Γ : StochasticGame Z I J) (lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1) :
    Γ.IsShapleyFixed lam (Γ.discValue lam) ∧
      (∀ w : Z → ℝ, Γ.IsShapleyFixed lam w → w = Γ.discValue lam) ∧
      (∃ x : Z → PMF I, Γ.IsDiscOptimalStationary lam x) ∧
      (∀ c : ℝ, (∀ z a b, c ≤ Γ.r z a b) → ∀ z, c ≤ Γ.discValue lam z) ∧
      (∀ c : ℝ, (∀ z a b, Γ.r z a b ≤ c) → ∀ z, Γ.discValue lam z ≤ c) := by sorry

end StochGameMemory
