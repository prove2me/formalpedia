-- Prove2me | Theorems.hex_7d.hex_17.Thm_Formalism_L2_Col_zc_eq
-- name    : Formalism.L2.Col.zc_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T20:41:18.381589+00:00
-- url     : https://prove2.me/theorems/7d17c3c2-ffd1-571a-a246-589876f993bd
-- title:
--   Col: zc eq
-- statement:
--   The Col construction uses the zc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedXpT.lean#L87-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedXpT.lean#L87-L104

import Definitions.hex_a4.hex_bd.Def_Formalism_LocalToGlobal_Columns_TiedXpV
import Definitions.hex_72.hex_53.Def_Formalism_LocalToGlobal_Columns_TiedAtT
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Definitions.hex_8b.hex_3b.Def_Formalism_LocalToGlobal_Columns_TiedXpT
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d)

theorem Formalism.L2.Col.zc_eq (hS : SpStd d.toColBase) :
    ∃ c : d.host.E, c ≠ 0 ∧ CF.zc (d.colRec a) = Pi.single (lastIdx (d.R.N d.R.m)) c := by sorry
