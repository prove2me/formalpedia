-- Prove2me | Theorems.hex_d1.hex_ec.Thm_ProperEqExtensive_Sec5_polymatrix_of_partner
-- name    : ProperEqExtensive.Sec5.polymatrix_of_partner
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:39:42.50301+00:00
-- url     : https://prove2.me/theorems/d1ec01d8-edf6-5c09-98bc-c54d7716d4e7
-- title:
--   Polymatrix if each paying leaf involves at most one other player
-- statement:
--   A corrected sufficient condition for an extensive-form game to be polymatrix.
--
--   Let $\Gamma$ be an extensive-form game in sequence form with $n\ge 2$ players. Each leaf $z$ has payoffs $\mathrm{pay}_i(z)$ and last sequences $\sigma_k(z)$, and $u_i(x)=\sum_z\mathrm{pay}_i(z)\prod_k x_k[\sigma_k(z)]$. Suppose that for every leaf $z$ and every player $i$ with $\mathrm{pay}_i(z)\ne 0$, at most one player $k\ne i$ has a non-empty last sequence $\sigma_k(z)\ne\varnothing$. In other words, every leaf that pays player $i$ is reached through decision points of at most one player other than $i$.
--
--   Then $\Gamma$ is polymatrix: for every player $i$ there are matrices $A_{ij}\in\mathbb R^{\Sigma_i\times\Sigma_j}$ ($j\ne i$) such that
--   $$u_i(x)=\sum_{j\ne i}x_i^\top A_{ij}\,x_j\qquad\text{for all }x\in\prod_k X_k .$$
--
--   This corrects the remark after Lemma 5.4 that a game is polymatrix "if each root-to-leaf path contains only decision points for at most two players", which fails for three players. It covers two-player games, and games in which each leaf pays only players whose decisions, together with those of at most one other player, lead to it.
--
--   **Formalization Note** "$\sigma_k(z)\ne\varnothing$" is `t.seq k ≠ (Γ.T k).root`, and polymatrix is `EFG.IsPolymatrix`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), paragraph after Lemma 5.4 (definition of polymatrix extensive-form games), p. 14 (PDF p. 16); corrected sufficient condition.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec5

open ProperEqExtensive

theorem polymatrix_of_partner (Γ : EFG) (h2 : 2 ≤ Γ.n)
    (h : ∀ t ∈ Γ.terms, ∀ i, t.pay i ≠ 0 →
      ((Finset.univ.erase i).filter (fun k => t.seq k ≠ (Γ.T k).root)).card ≤ 1) :
    Γ.IsPolymatrix := by sorry

end ProperEqExtensive.Sec5
