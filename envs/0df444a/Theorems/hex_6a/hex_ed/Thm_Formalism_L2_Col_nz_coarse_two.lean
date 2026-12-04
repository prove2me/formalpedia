-- Prove2me | Theorems.hex_6a.hex_ed.Thm_Formalism_L2_Col_nz_coarse_two
-- name    : Formalism.L2.Col.nz_coarse_two
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:53:28.771632+00:00
-- url     : https://prove2.me/theorems/6aede533-fed6-53bd-8fc7-c87cee2aafed
-- title:
--   Col: nz coarse two
-- statement:
--   The Col construction uses the nz coarse two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZ.lean#L80-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZ.lean#L80-L85

import Mathlib
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {n : ℕ}
variable {κ K : Type} [CommRing κ] [Field K]

theorem Formalism.L2.Col.nz_coarse_two {a b x : ℕ} (hx : x < a + b) : coarse a [b] x = if x < a then 0 else 1 := by sorry
