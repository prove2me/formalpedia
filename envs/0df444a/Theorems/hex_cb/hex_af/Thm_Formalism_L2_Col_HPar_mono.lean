-- Prove2me | Theorems.hex_cb.hex_af.Thm_Formalism_L2_Col_HPar_mono
-- name    : Formalism.L2.Col.HPar_mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:43:41.077137+00:00
-- url     : https://prove2.me/theorems/cbaf1c4b-ed93-5d5f-a666-4fb822ece229
-- title:
--   Col: HPar mono
-- statement:
--   The Col construction uses the HPar mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZ.lean#L211-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZ.lean#L211-L214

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

theorem Formalism.L2.Col.HPar_mono {κ : Type} [CommRing κ] {n r : ℕ} (h : r ≤ n) (bl : List ℕ) {H₀ H₁ : Subgroup (GL (Fin r) κ)} (hH : H₀ ≤ H₁) :
    HPar n κ h bl H₀ ≤ HPar n κ h bl H₁ := by sorry
