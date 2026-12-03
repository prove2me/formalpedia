-- Prove2me | Theorems.hex_4b.hex_05.Thm_Formalism_L2_Col_RowPar_sgQ_anti
-- name    : Formalism.L2.Col.RowPar.sgQ_anti
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:31:36.012546+00:00
-- url     : https://prove2.me/theorems/4b051b49-b0f6-53ad-a95c-041672c74a67
-- title:
--   Row Par: sg Q anti
-- statement:
--   The Row Par construction uses the sg Q anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L235-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L235-L237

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
open Formalism.L2.Col.RowPar
variable {R : Ranks} (P : HCParam R)

theorem Formalism.L2.Col.RowPar.sgQ_anti : Antitone (of P).sgQ := by sorry
