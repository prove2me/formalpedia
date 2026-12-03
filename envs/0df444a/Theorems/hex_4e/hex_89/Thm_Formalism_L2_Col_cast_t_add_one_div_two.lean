-- Prove2me | Theorems.hex_4e.hex_89.Thm_Formalism_L2_Col_cast_t_add_one_div_two
-- name    : Formalism.L2.Col.cast_t_add_one_div_two
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:31:06.526908+00:00
-- url     : https://prove2.me/theorems/4e899e60-8aad-5608-a3db-3fc3a99380a3
-- title:
--   Col: cast t add one div two
-- statement:
--   The Col construction uses the cast t add one div two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L423-L427
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L423-L427

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions

theorem Formalism.L2.Col.cast_t_add_one_div_two (R : Ranks) : (((R.t + 1) / 2 : ℕ) : ℚ) = ((R.t : ℚ) + 1) / 2 := by sorry
