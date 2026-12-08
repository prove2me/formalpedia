-- Prove2me | Theorems.hex_6e.hex_bf.Thm_Formalism_L2_Col_sl_ocbM_ins
-- name    : Formalism.L2.Col.sl_ocbM_ins
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T03:19:12.128951+00:00
-- url     : https://prove2.me/theorems/6ebf4b0e-b853-52da-bf27-ac9bbab76fa2
-- title:
--   Col: sl ocb M ins
-- statement:
--   The Col construction uses the sl ocb M ins property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L461-L467
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L461-L467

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

theorem Formalism.L2.Col.sl_ocbM_ins (M : GL (Fin N) κ) (p p' : ℕ) (hp : p < N) (hp' : p' < N) :
    ocbM (insGL κ N c k N' hk hN' M) (if p < k then p else p + c) (if p' < k then p' else p' + c) = ocbM M p p' := by sorry
