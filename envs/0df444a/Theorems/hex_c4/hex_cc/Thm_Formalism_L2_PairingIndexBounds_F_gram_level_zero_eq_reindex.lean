-- Prove2me | Theorems.hex_c4.hex_cc.Thm_Formalism_L2_PairingIndexBounds_F_gram_level_zero_eq_reindex
-- name    : Formalism.L2.PairingIndexBounds.F.gram_level_zero_eq_reindex
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:28:39.336992+00:00
-- url     : https://prove2.me/theorems/c4cc73d9-dcbf-5f02-b88c-7147690cb2c9
-- title:
--   F: gram level zero eq reindex
-- statement:
--   The F construction uses the gram level zero eq reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/OrthogonalChartLevels/GramLevelZeroEqReindex.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/OrthogonalChartLevels/GramLevelZeroEqReindex.lean#L56-L59

import Definitions.hex_43.hex_99.Def_Formalism_LocalToGlobal_GroupLattices_StdSubAtOfRing
import Definitions.hex_bf.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_TiedRec
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_48.hex_72.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_GramLevelZeroEqReindex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.F
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.PairingIndexBounds.F.gram_level_zero_eq_reindex (D : D7) :
    gramN D 0 (Nat.zero_le _) = D.sp.gram0.reindex (finCongr (rank_eq_first_level D.R)) (finCongr (rank_eq_first_level D.R)) := by sorry
