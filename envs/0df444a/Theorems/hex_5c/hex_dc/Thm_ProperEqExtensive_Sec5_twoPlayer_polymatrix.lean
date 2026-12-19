-- Prove2me | Theorems.hex_5c.hex_dc.Thm_ProperEqExtensive_Sec5_twoPlayer_polymatrix
-- name    : ProperEqExtensive.Sec5.twoPlayer_polymatrix
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:34:53.090403+00:00
-- url     : https://prove2.me/theorems/5cdc08ea-1066-5537-9b0e-bc3448c3881f
-- title:
--   Two-player extensive-form games are polymatrix
-- statement:
--   Two-player extensive-form games are polymatrix.
--
--   Let $\Gamma$ be an extensive-form game with $n=2$ players in sequence form: each leaf $z$ has payoffs $\mathrm{pay}_i(z)$ (including chance probabilities) and last sequences $\sigma_1(z),\sigma_2(z)$. Player $i$'s utility is
--   $$u_i(x)=\sum_z \mathrm{pay}_i(z)\,x_1[\sigma_1(z)]\,x_2[\sigma_2(z)] .$$
--   Then for each player $i$, with $j\ne i$ the other player, there is a matrix $A_{ij}\in\mathbb R^{\Sigma_i\times\Sigma_j}$ such that
--   $$u_i(x_i,x_j)=x_i^\top A_{ij}\,x_j\qquad\text{for all sequence-form strategies } x_i\in X_i,\ x_j\in X_j .$$
--   Concretely, $A_{ij}[\sigma,\tau]=\sum\{\mathrm{pay}_i(z): \sigma_i(z)=\sigma,\ \sigma_j(z)=\tau\}$.
--
--   The source records this ("Two-player games are obviously polymatrix", p. 14) after the definition of polymatrix games in Lemma 5.4. With Lemma 5.4, it implies that for two-player games the fixed-point circuit is piecewise linear, which places the problem in PPAD (Theorem 5.7).
--
--   **Formalization Note** `EFG.IsPolymatrix` asks, for each player $i$, for matrices $A_{ij}$ with $u_i(x)=\sum_{j\ne i}x_i^\top A_{ij}x_j$ on the product of the sequence-form polytopes.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), paragraph after Lemma 5.4 ('Two-player games are obviously polymatrix'), p. 14 (PDF p. 16).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec5

open ProperEqExtensive

theorem twoPlayer_polymatrix (Γ : EFG) (h : Γ.n = 2) : Γ.IsPolymatrix := by sorry

end ProperEqExtensive.Sec5
