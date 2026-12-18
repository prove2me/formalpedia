-- Prove2me | Theorems.hex_9c.hex_54.Thm_OptCorrEqEFG_three_player_threshold_embedding
-- name    : OptCorrEqEFG.three_player_threshold_embedding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:01:29.091208+00:00
-- url     : https://prove2.me/theorems/9c544111-3769-575e-9cc8-49d8ab7272bd
-- title:
--   Embedding the normal-form welfare threshold in an extensive-form game
-- statement:
--   The welfare-threshold problem for three-player tabulated games admits a polynomial-time many-one reduction to behavioral Nash threshold in finite extensive-form games of perfect recall.
--
--   $$
--   \mathrm{Threshold}_{\rm welfare}(\mathrm{Nash}_3)\ \le_p\ \mathrm{Threshold}(\mathrm{Nash}).
--   $$
--
--   The three players choose in succession without observing the earlier choices. The objective totals their payoffs.
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, https://arxiv.org/abs/2507.11509v2, Section 6.1 and Appendix H.1, equations (34)–(40), p. 51. Bilò and Mavronicolas, A Catalog of ∃R-Complete Decision Problems About Nash Equilibria in Multi-Player Games, STACS 2016, Theorem 10, group II, https://doi.org/10.4230/LIPIcs.STACS.2016.17. Also Berthelsen and Hansen, https://arxiv.org/abs/2001.05196, Theorem 2, pp. 7–8.

import Definitions.hex_57.hex_b7.Def_OptCorrEqEFG_ThreePlayerTree
import Definitions.hex_b8.hex_b6.Def_OptCorrEqEFG_Problems
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
open OptCorrEqEFG

theorem OptCorrEqEFG.three_player_threshold_embedding :
    CookPvsNP.PolyReducible ThreePlayer.welfareLanguage (thrLang ThresholdNash) := by sorry
