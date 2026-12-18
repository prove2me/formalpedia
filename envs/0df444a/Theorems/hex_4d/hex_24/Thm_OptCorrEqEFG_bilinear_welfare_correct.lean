-- Prove2me | Theorems.hex_4d.hex_24.Thm_OptCorrEqEFG_bilinear_welfare_correct
-- name    : OptCorrEqEFG.bilinear_welfare_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:26:07.245208+00:00
-- url     : https://prove2.me/theorems/4d2477f4-5675-5838-a09c-1e333894f7c6
-- title:
--   Bilinear feasibility and nonnegative Nash welfare
-- statement:
--   For positive dimensions, the signed payoff tables form a valid three-player game. A homogeneous integer bilinear system is feasible on two probability simplices exactly when the game has a mixed Nash equilibrium with nonnegative total payoff.
--   $$
--   \exists x,y\in\Delta\ \forall t,\ x^\top A_t y=0
--   \quad\Longleftrightarrow\quad
--   \exists\sigma\in\mathrm{NE}(G'_0),\ \sum_i u_i(\sigma)\ge0.
--   $$
--   This is the game-theoretic equivalence in the normal-form welfare reduction.
-- source:
--   Berthelsen and Hansen, On the Computational Complexity of Decision Problems about Multi-Player Nash Equilibria, https://arxiv.org/abs/2001.05196, Proposition 2, Definition 1, Lemma 1, Proposition 3 and Theorem 2, pp. 6–8.

import Definitions.hex_7b.hex_ce.Def_OptCorrEqEFG_BilinearGame
open OptCorrEqEFG.BilinearGame HZFixp.Main

theorem OptCorrEqEFG.bilinear_welfare_correct (S : System) (hn : 0 < S.n) (hk : 0 < S.k) :
    (normal S).IsInstance ∧
      (Feasible S ↔ ∃ σ : (i : Fin 3) → Fin ((normal S).ms i) → ℝ,
        AGT.IsMixedNash (normal S).payoff σ ∧ 0 ≤ ∑ i, AGT.expectedPayoff (normal S).payoff σ i) := by sorry
