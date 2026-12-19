-- Prove2me | Theorems.hex_62.hex_97.Thm_ProperEqExtensive_L54_uvec_poly
-- name    : ProperEqExtensive.L54.uvec_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:17:26.574434+00:00
-- url     : https://prove2.me/theorems/6297fcc1-b122-52fc-9227-bb2983f2f671
-- title:
--   Utility vectors are polynomials of degree $n-1$ in the opponents' strategies
-- statement:
--   Each player's utility vector in an extensive-form game is a polynomial of degree at most $n-1$ in the opponents' sequence-form strategies, with rational coefficients.
--
--   Let $\Gamma$ be an $n$-player extensive-form game in sequence form with leaf payoffs $\mathrm{pay}_i(z)\in\mathbb Q$. For a profile $x=(x_1,\dots,x_n)$, player $i$'s utility vector $u_i=u_i(\cdot,x_{-i})\in\mathbb R^{\Sigma_i}$ has entries
--   $$
--   u_i[\sigma]=\sum_{z:\ \sigma_i(z)=\sigma}\mathrm{pay}_i(z)\prod_{j\neq i}x_j[\sigma_j(z)].
--   $$
--   For every player $i$ and sequence $\sigma\in\Sigma_i$ there is a polynomial $p_{i,\sigma}$ with rational coefficients in the variables $\{x_j[\tau]\}$ such that:
--
--   1. $p_{i,\sigma}$ has total degree at most $n-1$;
--   2. $p_{i,\sigma}$ involves no variable of player $i$;
--   3. $u_i[\sigma]=p_{i,\sigma}(x)$ for every profile $x$.
--
--   This is the remark in step 1 of the proof of Lemma 5.4 of the source: "Compute the utility vector $u_i:=u_i(\cdot,x_{-i})\in\mathbb R^{d_i}$. For polymatrix games, this is linear in the input; for general $n$-player games, this is a polynomial of degree $n-1$ in the input." It is why the circuit of Lemma 5.4 needs multiplication gates (and is a $\mathrm{FIXP}$ rather than a $\mathrm{PPAD}$ circuit) for games with three or more players.
--
--   **Formalization Note** The utility vector is `EFG.uvec` from the platform definition `ProperEqExtensive_Seq`; polynomials are `MvPolynomial` over $\mathbb Q$ in variables indexed by pairs (player, sequence), evaluated in $\mathbb R$ with `aeval`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 5, p. 14 (PDF p. 16), proof of Lemma 5.4, step 1.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.L54

open ProperEqExtensive

theorem uvec_poly (Γ : EFG) (i : Fin Γ.n) (σ : Fin (Γ.T i).m) :
    ∃ p : MvPolynomial (Σ j : Fin Γ.n, Fin (Γ.T j).m) ℚ,
      p.totalDegree ≤ Γ.n - 1 ∧ (∀ v ∈ p.vars, v.1 ≠ i) ∧
      ∀ x : Γ.Profile, MvPolynomial.aeval (fun v : (Σ j : Fin Γ.n, Fin (Γ.T j).m) => x v.1 v.2) p =
        Γ.uvec i x σ := by sorry

end ProperEqExtensive.L54
