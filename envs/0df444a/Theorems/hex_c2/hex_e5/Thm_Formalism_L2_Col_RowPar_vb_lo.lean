-- Prove2me | Theorems.hex_c2.hex_e5.Thm_Formalism_L2_Col_RowPar_vb_lo
-- name    : Formalism.L2.Col.RowPar.vb_lo
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:31:17.459269+00:00
-- url     : https://prove2.me/theorems/c2e5ee53-0de8-55a0-96be-3a613bcaf21b
-- title:
--   Row Par: vb lo
-- statement:
--   The Row Par construction uses the vb lo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L90-L93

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

theorem Formalism.L2.Col.RowPar.vb_lo {n : ℕ} (h : n < R.k - 1) : (of P).vb n = P.v ⟨n, h⟩ := by sorry
