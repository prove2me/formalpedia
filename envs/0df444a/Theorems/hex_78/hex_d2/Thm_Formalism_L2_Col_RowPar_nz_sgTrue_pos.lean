-- Prove2me | Theorems.hex_78.hex_d2.Thm_Formalism_L2_Col_RowPar_nz_sgTrue_pos
-- name    : Formalism.L2.Col.RowPar.nz_sgTrue_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:49:24.003589+00:00
-- url     : https://prove2.me/theorems/78d2c42f-b35b-511a-b739-5727f5d06142
-- title:
--   Row Par: nz sg True pos
-- statement:
--   The Row Par construction uses the nz sg True pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZw.lean#L133-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZw.lean#L133-L147

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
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
variable (R : Ranks)
variable {R}

theorem Formalism.L2.Col.RowPar.nz_sgTrue_pos (P : HCParam R) (a : Fin (R.N R.m - 1)) (h : R.r ≤ a.1) :
    (((RowPar.of P).sgTrue).w (posX R a) : ℚ) = -(RowPar.of P).eAt ((a.1 - R.r) / R.t) + sX R ((a.1 - R.r) / R.t) := by sorry
