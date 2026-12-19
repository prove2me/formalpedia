-- Prove2me | Theorems.hex_c8.hex_cc.Thm_ProperEqExtensive_L56_decoupled_pe_iff
-- name    : ProperEqExtensive.L56.decoupled_pe_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:05:00.543195+00:00
-- url     : https://prove2.me/theorems/c8ccddf7-072f-5112-a6f7-c006f90dedec
-- title:
--   Proper equilibria of decoupled games: each player supported on value-optimal sequences
-- statement:
--   This characterizes the normal-form proper equilibria of a decoupled extensive-form game, extending the one-player characterization.
--
--   Let $\Gamma$ be an extensive-form game in sequence form that is *decoupled*: each player's utility vector $u_i$ does not depend on the profile. For player $i$ and a sequence $\sigma$ of player $i$ let
--   $$
--   u_i^*(\sigma)=\max\{\langle u_i,y\rangle : y\in X_i,\ y[\sigma]=1\}
--   $$
--   (LP (3)). Then a profile $x=(x_1,\dots,x_n)$ is a normal-form proper equilibrium of $\Gamma$ (in expectation) if and only if, for every player $i$,
--
--   1. $x_i\in X_i$, and
--   2. $x_i[\sigma]=0$ for every sequence $\sigma$ with $u_i^*(\sigma)<u_i^*(\varnothing)$.
--
--   In a decoupled game, properness therefore reduces to each player avoiding every sequence from which their optimal value is no longer reachable. The players' conditions are independent of one another, and the proper equilibria form a product of faces of the sequence-form polytopes.
--
--   **Formalization Note** Decoupledness is the hypothesis `∀ i x y, Γ.uvec i x = Γ.uvec i y`; every one-player game satisfies it.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), LP (3) (PDF p. 9), Section 4 and Theorem 4.2 (PDF pp. 10-12).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.L56

open ProperEqExtensive

theorem decoupled_pe_iff (Γ : EFG) (hdec : ∀ i (x y : Γ.Profile), Γ.uvec i x = Γ.uvec i y)
    (x : Γ.Profile) :
    Γ.IsNFProperEqPoint x ↔ ∀ i, x i ∈ (Γ.T i).seqPoly ∧
      ∀ σ, (Γ.T i).ustar (Γ.uvec i x) σ < (Γ.T i).ustar (Γ.uvec i x) (Γ.T i).root → x i σ = 0 := by
  sorry

end ProperEqExtensive.L56
