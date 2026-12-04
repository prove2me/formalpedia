-- Prove2me | Theorems.hex_7b.hex_91.Thm_Formalism_L2_Col_HPar_inf_fixCol
-- name    : Formalism.L2.Col.HPar_inf_fixCol
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:26:30.447624+00:00
-- url     : https://prove2.me/theorems/7b9189cc-fdca-5b5e-9386-61cc41f22f1c
-- title:
--   Col: HPar inf fix Col
-- statement:
--   The Col construction uses the HPar inf fix Col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsLemmas.lean#L101-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsLemmas.lean#L101-L130

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {κ K : Type} [CommRing κ] [Field K] {n r : ℕ}

theorem Formalism.L2.Col.HPar_inf_fixCol (h : r ≤ n) (bl : List ℕ) {c : ℕ} (hc : c < r) :
    HPar n κ h bl (HU κ r ⊓ fixCol r κ c) = uniUT n κ r bl ⊓ fixCol n κ c := by sorry
