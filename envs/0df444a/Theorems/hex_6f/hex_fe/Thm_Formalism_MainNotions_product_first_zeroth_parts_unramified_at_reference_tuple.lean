-- Prove2me | Theorems.hex_6f.hex_fe.Thm_Formalism_MainNotions_product_first_zeroth_parts_unramified_at_reference_tuple
-- name    : Formalism.MainNotions.product_first_zeroth_parts.unramified_at_reference_tuple
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:08:09.785851+00:00
-- url     : https://prove2.me/theorems/6ffe6b8d-000f-5f5c-ba4e-635dcf004eca
-- title:
--   product first zeroth parts: unramified at reference tuple
-- statement:
--   The product first zeroth parts construction uses the unramified at reference tuple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L164-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L164-L165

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

theorem Formalism.MainNotions.product_first_zeroth_parts.unramified_at_reference_tuple (Dx : DivX D) (u : D.what₂.Word) : UnrT D Dx u D.what₂.mu0 := by sorry
