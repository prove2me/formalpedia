-- Prove2me | Theorems.hex_b2.hex_47.Thm_Formalism_L2_Col_sl_ocbM
-- name    : Formalism.L2.Col.sl_ocbM
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T03:17:40.125535+00:00
-- url     : https://prove2.me/theorems/b2479965-1356-59bb-8086-1af502935eed
-- title:
--   Col: sl ocb M
-- statement:
--   The Col construction uses the sl ocb M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L175-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L175-L177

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
variable {κ : Type} [CommRing κ]

theorem Formalism.L2.Col.sl_ocbM {N : ℕ} (M : GL (Fin N) κ) (p p' : Fin N) : ocbM M p.val p'.val = (M : Matrix (Fin N) (Fin N) κ) p p' := by sorry
