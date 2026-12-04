-- Prove2me | Theorems.hex_aa.hex_11.Thm_Formalism_L2_Col_nz_coarseX
-- name    : Formalism.L2.Col.nz_coarseX
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:53:19.891285+00:00
-- url     : https://prove2.me/theorems/aa1174a0-aa58-5ca9-97b2-b938498ed992
-- title:
--   Col: nz coarse X
-- statement:
--   The Col construction uses the nz coarse X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZw.lean#L109-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZw.lean#L109-L112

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

theorem Formalism.L2.Col.nz_coarseX {a : ℕ} (h1 : R.r ≤ a) (h2 : a < R.N R.m - 1) :
    coarse R.r (List.replicate R.m R.t) a = (a - R.r) / R.t + 1 := by sorry
