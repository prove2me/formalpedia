-- Prove2me | Theorems.hex_6e.hex_3a.Thm_GlobalTheory_LevelBudget_ETpi_le
-- name    : GlobalTheory.LevelBudget.ETpi_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:29:25.16371+00:00
-- url     : https://prove2.me/theorems/6e3a612a-7b5a-579a-83e7-655774dfb92d
-- title:
--   Level Budget: ETpi le
-- statement:
--   The Level Budget construction uses the ETpi le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdmissibleOffTypeFamilyBound.lean#L13-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdmissibleOffTypeFamilyBound.lean#L13-L36

import Mathlib
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_18.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UBoundOffTop
import Definitions.hex_d2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VAddNonnegOfIsIntegral
import Definitions.hex_98.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleOffTypeFamilyBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
open GlobalTheory GlobalTheory.LevelBudget
variable {D : D7} {L : SizeData₂ D}

theorem GlobalTheory.LevelBudget.ETpi_le (h : SizesAt L) (P : ParameterChoice' D L) (hx : 2 ≤ L.sc.x) (u : D.what₂.Word) :
    Formalism.MainNotions.product_first_zeroth_parts.ETpi D u ≤ 12 * D.R.f * L.sc.b := by sorry
