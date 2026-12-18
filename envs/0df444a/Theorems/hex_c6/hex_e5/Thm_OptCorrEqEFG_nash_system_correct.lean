-- Prove2me | Theorems.hex_c6.hex_e5.Thm_OptCorrEqEFG_nash_system_correct
-- name    : OptCorrEqEFG.nash_system_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:48:10.23292+00:00
-- url     : https://prove2.me/theorems/c6e5cf1e-d038-5744-9c97-b22e7784b642
-- title:
--   Feasibility of the behavioral Nash threshold system
-- statement:
--   Let $G$ be a finite well-formed game with perfect recall, with rational payoff weights $\omega$ and rational threshold $\lambda$. Then
--
--   $$
--   \exists\,\tau\text{ behavioral Nash},\quad \sum_i \omega_i E_\tau(U_i)\ge\lambda
--   \quad\Longleftrightarrow\quad
--   \text{the system (34)–(40) is feasible}.
--   $$
--
--   The continuation variables in this system certify that each player optimizes against the other players' behavioral strategies. Only prefixes of personal histories at leaves enter the constraints.
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, https://arxiv.org/abs/2507.11509v2, Appendix H.1, p. 51, equations (34)–(40).

import Definitions.hex_52.hex_82.Def_OptCorrEqEFG_NashSystem
open OptCorrEqEFG

theorem OptCorrEqEFG.nash_system_correct {V : Type} [Fintype V] [DecidableEq V] (G : EFG V) (hg : G.WellFormed)
    (hp : G.PerfectRecall) (ω : Fin G.n → ℚ) (lam : ℚ) :
    (∃ τ : G.BProf, G.IsBehavioral τ ∧ G.IsNash τ ∧ (lam : ℝ) ≤ G.bexpObj τ ω) ↔
      G.NashSystem ω lam := by sorry
