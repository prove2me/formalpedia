-- Prove2me | Theorems.hex_55.hex_37.Thm_OptCorrEqEFG_three_player_tree_correct
-- name    : OptCorrEqEFG.three_player_tree_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:02:56.428395+00:00
-- url     : https://prove2.me/theorems/55378cf7-6800-58d7-b9ad-9327fab53c46
-- title:
--   Equilibrium and welfare in the three-level game tree
-- statement:
--   For an explicitly tabulated finite three-player game, the serial tree with one information set per player is a valid extensive-form game with perfect recall. For each rational threshold, it satisfies
--
--   $$
--   \exists\ \text{behavioral Nash with welfare}\ \ge q
--   \quad\Longleftrightarrow\quad
--   \exists\ \text{mixed Nash in the input tables with welfare}\ \ge q .
--   $$
--
--   The binary flat representation records the parents of all action prefixes and the three terminal utilities in the original tables.
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, https://arxiv.org/abs/2507.11509v2, Section 6.1 and Appendix H.1, equations (34)–(40), p. 51. Bilò and Mavronicolas, A Catalog of ∃R-Complete Decision Problems About Nash Equilibria in Multi-Player Games, STACS 2016, Theorem 10, group II, https://doi.org/10.4230/LIPIcs.STACS.2016.17. Also Berthelsen and Hansen, https://arxiv.org/abs/2001.05196, Theorem 2, pp. 7–8.

import Definitions.hex_57.hex_b7.Def_OptCorrEqEFG_ThreePlayerTree
import Definitions.hex_b8.hex_b6.Def_OptCorrEqEFG_Problems
open OptCorrEqEFG OptCorrEqEFG.ThreePlayer HZFixp.Main

theorem OptCorrEqEFG.three_player_tree_correct (D : NashInst) (q : ℚ) :
    ∃ hv : (ThrData.mk (flatGame D.1) [1,1,1] q).Valid,
      ThresholdNash ⟨⟨flatGame D.1,[1,1,1],q⟩,hv⟩ ↔
      ∃ σ : (i : Fin 3) → Fin (D.1.ms i) → ℝ, AGT.IsMixedNash D.1.payoff σ ∧
        (q : ℝ) ≤ ∑ i, AGT.expectedPayoff D.1.payoff σ i := by sorry
