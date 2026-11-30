-- Prove2me | Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
-- name    : ReciprocityTheory.MultiplicativeHeights.Closed.rank
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T14:37:06.820689+00:00
-- url     : https://prove2.me/theorems/acf58796-924c-4d1c-91e2-7554773e58c4
-- title:
--   Closed: rank
-- statement:
--   The Closed construction uses the rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/AlgAll.lean#L15-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/AlgAll.lean#L15-L15

import Definitions.hex_78.hex_be.Def_ReciprocityTheory_SemistableReduction_FinrankRestrictTotalDegree
import Definitions.hex_7a.hex_8f.Def_ReciprocityTheory_SemistableReduction_RankEqualityHolds
import Definitions.hex_90.hex_7d.Def_ReciprocityTheory_SemistableReduction_CauchyInequalityOnTorus
import Definitions.hex_d1.hex_88.Def_ReciprocityTheory_SemistableReduction_GenericImageFinite
import Definitions.hex_03.hex_bc.Def_ReciprocityTheory_SemistableReduction_IntegralClosureRankAndResidueTrdegLe
import Definitions.hex_7b.hex_44.Def_ReciprocityTheory_SemistableReduction_GaussExtensionAndResidueTrdegEq
import Mathlib
import Definitions.hex_67.hex_c0.Def_ReciprocityTheory_SemistableReduction_DetSubtypeCompAssociatedProd
import Definitions.hex_2e.hex_8a.Def_ReciprocityTheory_SemistableReduction_NormValuationEqFactorization
import Definitions.hex_10.hex_09.Def_ReciprocityTheory_SemistableReduction_AlgAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.Closed
open ReciprocityTheory.MultiplicativeHeights

theorem ReciprocityTheory.MultiplicativeHeights.Closed.rank : RankStatement := by sorry
