-- Prove2me | Theorems.hex_8d.hex_1a.Thm_Formalism_L2_Col_nz_posV_val
-- name    : Formalism.L2.Col.nz_posV_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:53:05.795585+00:00
-- url     : https://prove2.me/theorems/8d1a5c8e-d3f3-5293-b493-5e0122c5daf0
-- title:
--   Col: nz pos V val
-- statement:
--   The Col construction uses the nz pos V val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZw.lean#L230-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZw.lean#L230-L230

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
variable (R : Ranks) (j : ℕ)

theorem Formalism.L2.Col.nz_posV_val (i : Fin R.nV) : (posV R j i).1 = posVn R j i.1 := by sorry
