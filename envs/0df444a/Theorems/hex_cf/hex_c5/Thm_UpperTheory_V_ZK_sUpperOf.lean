-- Prove2me | Theorems.hex_cf.hex_c5.Thm_UpperTheory_V_ZK_sUpperOf
-- name    : UpperTheory.V.ZK.sUpperOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T01:31:31.316763+00:00
-- url     : https://prove2.me/theorems/cfc519d7-2d93-539c-b754-40970c892bcb
-- title:
--   ZK: s Upper Of
-- statement:
--   The ZK construction uses the s Upper Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/SUpperOf.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/SUpperOf.lean#L64-L66

import Definitions.hex_91.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_TorsionRankCounts_RankCount
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_TorsionRankCounts_TorsStab
import Definitions.hex_68.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_TorsionRankCounts_Descend
import Definitions.hex_2d.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_TorsionRankCounts_PhiZSeq
import Definitions.hex_8d.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_TorsionRankCounts_RankCountAlt
import Definitions.hex_e2.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_TorsionRankCounts_BockAbs
import Definitions.hex_12.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_TorsionRankCounts_FibCount
import Definitions.hex_52.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_SUpperOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UpperTheory.V UpperTheory.V.KL UpperTheory.V.ZK UpperTheory.V.ZK.Up

theorem UpperTheory.V.ZK.sUpperOf :
    UpperTheory.V.ZK.SUpperOf := by sorry
