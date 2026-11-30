-- Prove2me | Theorems.hex_a8.hex_1c.Thm_Formalism_MainNotions_product_first_zeroth_parts_gMramI_fm
-- name    : Formalism.MainNotions.product_first_zeroth_parts.gMramI_fm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:14:25.273261+00:00
-- url     : https://prove2.me/theorems/a81c62f0-3f4b-5982-b13d-960d7d8e4bb9
-- title:
--   product first zeroth parts: g Mram I fm
-- statement:
--   The product first zeroth parts construction uses the g Mram I fm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L146-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L146-L146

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
variable (D : D7) (u : D.what₂.Word)

theorem Formalism.MainNotions.product_first_zeroth_parts.gMramI_fm (i : ℕ) : gMramI (D.fm u) i = MramI D u i := by sorry
