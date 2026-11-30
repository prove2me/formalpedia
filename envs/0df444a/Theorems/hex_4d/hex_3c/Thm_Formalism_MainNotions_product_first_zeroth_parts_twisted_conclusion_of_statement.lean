-- Prove2me | Theorems.hex_4d.hex_3c.Thm_Formalism_MainNotions_product_first_zeroth_parts_twisted_conclusion_of_statement
-- name    : Formalism.MainNotions.product_first_zeroth_parts.twisted_conclusion_of_statement
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:08:56.805844+00:00
-- url     : https://prove2.me/theorems/4d3c96b5-181e-55a2-9fb7-c081520d7c86
-- title:
--   product first zeroth parts: twisted conclusion of statement
-- statement:
--   The product first zeroth parts construction uses the twisted conclusion of statement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L306-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L306-L308

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_54.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_WachTwistLocalTheory
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
variable (D : D7)
variable {D}
variable (D)
variable {D}

theorem Formalism.MainNotions.product_first_zeroth_parts.twisted_conclusion_of_statement (Dx : DivX D) (T : TwForms D) (u : D.what₂.Word) (C : ℝ) (h : TwistStatementAllTuples Dx T u C)
    (hS : HidaSetting D u) (hA : AdmTwAll Dx T u) : TwistedBounds Dx T u C := by sorry
