-- Prove2me | Theorems.hex_82.hex_ef.Thm_Formalism_L2_Col_nz_pV_eq
-- name    : Formalism.L2.Col.nz_pV_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:53:04.728599+00:00
-- url     : https://prove2.me/theorems/82efa609-cb81-5ddd-9cd6-e408962d1d99
-- title:
--   Col: nz p V eq
-- statement:
--   The Col construction uses the nz p V eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZw.lean#L234-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZw.lean#L234-L237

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
variable {R j}

theorem Formalism.L2.Col.nz_pV_eq (h2 : j ≤ R.m) : pV R j = RowPar.pOf R j := by sorry
