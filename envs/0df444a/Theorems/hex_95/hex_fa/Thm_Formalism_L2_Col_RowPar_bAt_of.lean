-- Prove2me | Theorems.hex_95.hex_fa.Thm_Formalism_L2_Col_RowPar_bAt_of
-- name    : Formalism.L2.Col.RowPar.bAt_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T05:31:09.129103+00:00
-- url     : https://prove2.me/theorems/95faef1d-936c-5c08-9acd-0c75a3f6a1be
-- title:
--   Row Par: b At of
-- statement:
--   The Row Par construction uses the b At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L68-L71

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

theorem Formalism.L2.Col.RowPar.bAt_of {n : ℕ} (h : n < R.m) : (of P).bAt n = P.b ⟨n, h⟩ := by sorry
