-- Prove2me | Theorems.hex_8b.hex_86.Thm_Formalism_L2_Col_gramP_eq
-- name    : Formalism.L2.Col.gramP_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T00:59:00.654015+00:00
-- url     : https://prove2.me/theorems/8b86068b-213b-510a-a0af-f688479b7f1e
-- title:
--   Col: gram P eq
-- statement:
--   The Col construction uses the gram P eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedCrd.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedCrd.lean#L39-L43

import Definitions.hex_e5.hex_d2.Def_Formalism_LocalToGlobal_Columns_WordFin
import Definitions.hex_7d.hex_65.Def_Formalism_LocalToGlobal_Columns_TiedCB
import Definitions.hex_f8.hex_b1.Def_Formalism_LocalToGlobal_Columns_TiedCrd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d)

theorem Formalism.L2.Col.gramP_eq (hS : SpStd d.toColBase) : CF.gramP (d.colRec a) = 1 := by sorry
