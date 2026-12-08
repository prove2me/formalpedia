-- Prove2me | Theorems.hex_b1.hex_32.Thm_Formalism_L2_Col_sl_ocbM_ins_row
-- name    : Formalism.L2.Col.sl_ocbM_ins_row
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T03:17:11.481539+00:00
-- url     : https://prove2.me/theorems/b132bc3c-f6bd-57af-a870-2b94bd273e80
-- title:
--   Col: sl ocb M ins row
-- statement:
--   The Col construction uses the sl ocb M ins row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L469-L482
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L469-L482

import Mathlib
import Definitions.hex_d0.hex_25.Def_Formalism_LocalToGlobal_Columns_OcbLevIsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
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
variable {κ : Type} [CommRing κ] {N c k N' : ℕ} (hk : k ≤ N) (hN' : N' = N + c)

theorem Formalism.L2.Col.sl_ocbM_ins_row (M : GL (Fin N) κ) (i i' : ℕ) (hi1 : k ≤ i) (hi2 : i < k + c) (hne : i ≠ i') :
    ocbM (insGL κ N c k N' hk hN' M) i i' = 0 := by sorry
