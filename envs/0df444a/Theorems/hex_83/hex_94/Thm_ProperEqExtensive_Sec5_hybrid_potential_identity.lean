-- Prove2me | Theorems.hex_83.hex_94.Thm_ProperEqExtensive_Sec5_hybrid_potential_identity
-- name    : ProperEqExtensive.Sec5.hybrid_potential_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:03:10.343197+00:00
-- url     : https://prove2.me/theorems/8394e1c0-01cf-535a-be8c-bee0cd454ce2
-- title:
--   Hybrid-sum potential for the multilinear extension of a potential EFG
-- statement:
--   In a potential extensive-form game, the telescoping sum of utility differences along hybrid profiles is an exact potential for the multilinear extension. This holds for profiles of arbitrary (signed, unnormalized) combinations of pure plans with fixed total weights.
--
--   Let $\Gamma$ be an $n$-player extensive-form game in sequence form. Player $j$ has the sequence set $\Sigma_j$, the finite set $S_j\subseteq\{0,1\}^{\Sigma_j}$ of pure sequence-form plans, and the multilinear utility $u_k(x)=\sum_{z}\mathrm{pay}_k(z)\prod_j x_j[\sigma_j(z)]$. Assume $\Gamma$ is a potential game: some $\Phi$ on pure profiles satisfies $u_i(s_i',s_{-i})-u_i(s)=\Phi(s_i',s_{-i})-\Phi(s)$ for all pure $s$, $i$, $s_i'$.
--
--   Fix totals $c\in\mathbb R^n$. Call a profile $y=(y_j)_j$ with $y_j\in\mathbb R^{\Sigma_j}$ *$c$-realizable* if every $y_j=\sum_{s\in S_j}w_j(s)\,s$ for some weights $w_j$ with $\sum_{s\in S_j}w_j(s)=c_j$. The weights may be negative. For a reference profile $x^0$ and $0\le r\le n$, let $h^r(y)$ take the players $j<r$ from $y$ and the others from $x^0$. Define
--
--   $$
--   H(y)=\sum_{k=0}^{n-1}\Big(u_k\big(h^{k+1}(y)\big)-u_k\big(h^{k}(y)\big)\Big).
--   $$
--
--   **Theorem.** Let $x$, $x'$ and $x^0$ be $c$-realizable, and suppose $x'_j=x_j$ for every $j\ne i$. Then
--
--   $$
--   H(x')-H(x)=u_i(x')-u_i(x).
--   $$
--
--   $H$ is computed from the utilities alone, with no access to $\Phi$. It is an exact potential for unilateral changes inside the set of $c$-realizable profiles. With integer-scaled plan mixtures (totals $c_j=\sum_{k<m_j}B^k$), it gives the integer-valued potential of the local search that places exact normal-form proper equilibria of potential games in $\mathsf{PLS}$ (Theorem 5.7(3)). Unlike $\Phi$, it is evaluated in polynomial time.
--
--   **Formalization Note** Profiles are `Γ.Profile`; realizability is stated inline with weights `w : (Fin m → ℝ) → ℝ` summed over the finset `(Γ.T j).pure`; players are indexed by `Fin Γ.n`, and $h^r$ is `fun j => if (j : ℕ) < r then y j else x0 j`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7(3) (PDF pp. 17-18: potential games, exact proper equilibrium in PLS via the potential of the plan-mixture perturbation); multilinear-extension argument as in Monderer–Shapley 1996, Potential Games.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec5

open ProperEqExtensive

theorem hybrid_potential_identity (Γ : EFG) (hΓ : Γ.IsPotential) (c : Fin Γ.n → ℝ)
    (x x' x0 : Γ.Profile)
    (hx : ∀ j, ∃ w : (Fin (Γ.T j).m → ℝ) → ℝ,
      ∑ s ∈ (Γ.T j).pure, w s = c j ∧ ∀ τ, x j τ = ∑ s ∈ (Γ.T j).pure, w s * s τ)
    (hx' : ∀ j, ∃ w : (Fin (Γ.T j).m → ℝ) → ℝ,
      ∑ s ∈ (Γ.T j).pure, w s = c j ∧ ∀ τ, x' j τ = ∑ s ∈ (Γ.T j).pure, w s * s τ)
    (hx0 : ∀ j, ∃ w : (Fin (Γ.T j).m → ℝ) → ℝ,
      ∑ s ∈ (Γ.T j).pure, w s = c j ∧ ∀ τ, x0 j τ = ∑ s ∈ (Γ.T j).pure, w s * s τ)
    (i : Fin Γ.n) (hne : ∀ j, j ≠ i → x' j = x j) :
    (∑ k : Fin Γ.n, (Γ.U k (fun j => if (j : ℕ) < (k : ℕ) + 1 then x' j else x0 j) -
        Γ.U k (fun j => if (j : ℕ) < (k : ℕ) then x' j else x0 j))) -
      (∑ k : Fin Γ.n, (Γ.U k (fun j => if (j : ℕ) < (k : ℕ) + 1 then x j else x0 j) -
        Γ.U k (fun j => if (j : ℕ) < (k : ℕ) then x j else x0 j))) =
      Γ.U i x' - Γ.U i x := by sorry

end ProperEqExtensive.Sec5
