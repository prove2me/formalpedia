-- Prove2me | Theorems.hex_8e.hex_b6.Thm_Formalism_BasicNotions_Ranks_one_le_n
-- name    : Formalism.BasicNotions.Ranks.one_le_n
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:42:30.600057+00:00
-- url     : https://prove2.me/theorems/8eb6b201-5c9c-4470-915a-5e9a100b3126
-- title:
--   Ranks: one le n
-- statement:
--   The Ranks construction uses the one le n property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ColumnWeightSpreadOffTop.lean#L34-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ColumnWeightSpreadOffTop.lean#L34-L34

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.FrobeniusOrbits
noncomputable section
open Formalism Formalism.BasicNotions

theorem Formalism.BasicNotions.Ranks.one_le_n (R : Ranks) : 1 ≤ R.n := by sorry
