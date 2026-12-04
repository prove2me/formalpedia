-- Prove2me | Theorems.hex_6f.hex_18.Thm_Formalism_L2_Col_blockZero_eq_restrictedBlock
-- name    : Formalism.L2.Col.blockZero_eq_restrictedBlock
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:18:34.311847+00:00
-- url     : https://prove2.me/theorems/6f1880cd-4ba5-5258-bb32-36ac7308292f
-- title:
--   Col: block Zero eq restricted Block
-- statement:
--   The Col construction uses the block Zero eq restricted Block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelDiv.lean#L85-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelDiv.lean#L85-L89

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {κ : Type} [CommRing κ] {n r : ℕ}

theorem Formalism.L2.Col.blockZero_eq_restrictedBlock (h : r ≤ n) (bl : List ℕ) {M : GL (Fin n) κ} (hM : M ∈ blockUT n κ r bl)
    (hM' : M ∈ Formalism.L2.DIV.blockTri (Formalism.L2.DIV.blk2 r)) : blk0 n κ h bl ⟨M, hM⟩ = Formalism.L2.DIV.upperLeftBlock h M := by sorry
