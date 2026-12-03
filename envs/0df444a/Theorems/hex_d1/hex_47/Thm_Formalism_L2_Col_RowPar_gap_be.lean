-- Prove2me | Theorems.hex_d1.hex_47.Thm_Formalism_L2_Col_RowPar_gap_be
-- name    : Formalism.L2.Col.RowPar.gap_be
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:30:55.408161+00:00
-- url     : https://prove2.me/theorems/d14713c6-8860-579b-b2f3-d6f6c235eb8e
-- title:
--   Row Par: gap be
-- statement:
--   The Row Par construction uses the gap be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L106-L108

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

theorem Formalism.L2.Col.RowPar.gap_be {c : ℕ} (h : c < R.m) : ((R.t : ℚ) + 3) / 2 ≤ (of P).eAt c - (of P).bAt c := by sorry
