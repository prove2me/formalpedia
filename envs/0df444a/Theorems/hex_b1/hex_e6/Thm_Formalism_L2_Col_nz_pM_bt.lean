-- Prove2me | Theorems.hex_b1.hex_e6.Thm_Formalism_L2_Col_nz_pM_bt
-- name    : Formalism.L2.Col.nz_pM_bt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:36:53.389005+00:00
-- url     : https://prove2.me/theorems/b1e6a52a-cf7e-5e8c-9ea1-d2dd3e741811
-- title:
--   Col: nz p M bt
-- statement:
--   The Col construction uses the nz p M bt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZ.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZ.lean#L19-L26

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

theorem Formalism.L2.Col.nz_pM_bt (κ : Type) [CommRing κ] {β : ℕ → ℕ} (s : Equiv.Perm (Fin n)) (hβ : ∀ b : Fin n, β (s b).val = β b.val) :
    permGL κ s ∈ btG n κ β := by sorry
