-- Prove2me | Theorems.hex_8b.hex_d4.Thm_Formalism_MainNotions_N_Ln34_RankLink_rank_link_holds
-- name    : Formalism.MainNotions.N.Ln34.RankLink.rank_link_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:31:54.235613+00:00
-- url     : https://prove2.me/theorems/8bd405cb-cf24-592b-ba08-5d6bfc43d451
-- title:
--   Rank Link: rank link holds
-- statement:
--   The Rank Link construction uses the rank link holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/RankLinkProof.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/RankLinkProof.lean#L84-L88

import Definitions.hex_88.hex_a1.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondRankCount
import Definitions.hex_a3.hex_f5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GeneratorBoundOfHypotheses
import Definitions.hex_ea.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankLinkProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.RankLink
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
set_option maxHeartbeats 1000000

theorem Formalism.MainNotions.N.Ln34.RankLink.rank_link_holds : Formalism.MainNotions.N.Ln34.SecondPropositionOfRank := by sorry
