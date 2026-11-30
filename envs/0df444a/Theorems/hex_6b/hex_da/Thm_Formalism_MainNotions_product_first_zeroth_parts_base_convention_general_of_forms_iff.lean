-- Prove2me | Theorems.hex_6b.hex_da.Thm_Formalism_MainNotions_product_first_zeroth_parts_base_convention_general_of_forms_iff
-- name    : Formalism.MainNotions.product_first_zeroth_parts.base_convention_general_of_forms_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:14:22.011425+00:00
-- url     : https://prove2.me/theorems/6bda7588-3f6f-5eab-9662-c75855a5b7fe
-- title:
--   product first zeroth parts: base convention general of forms iff
-- statement:
--   The product first zeroth parts construction uses the base convention general of forms iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L199-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L199-L200

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_54.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_WachTwistLocalTheory
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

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

theorem Formalism.MainNotions.product_first_zeroth_parts.base_convention_general_of_forms_iff (u : D.what₂.Word) :
    BaseConventionGeneral D u (fun i => (D.mem u).C.cls i) (D.clsLat u) (D.detCls u) ↔ admB D u := by sorry
