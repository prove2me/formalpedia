-- Prove2me | Theorems.hex_8c.hex_8e.Thm_Formalism_MainNotions_product_first_zeroth_parts_sharp_t5_twist_at_place_tuple
-- name    : Formalism.MainNotions.product_first_zeroth_parts.sharp_t5_twist_at_place_tuple
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:17:16.296817+00:00
-- url     : https://prove2.me/theorems/8c8e0dbb-2ddf-58da-8c5c-0750b9a16206
-- title:
--   product first zeroth parts: sharp t5 twist at place tuple
-- statement:
--   The product first zeroth parts construction uses the sharp t5 twist at place tuple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L428-L431
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L428-L431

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
open Formalism.BasicNotions.DV
variable {D : D7}

theorem Formalism.MainNotions.product_first_zeroth_parts.sharp_t5_twist_at_place_tuple (Dx : DivX D) (T : TwForms D) (u : D.what₂.Word) (h : TupleChainSharpColumnValuation Dx T u) (w : D.what₂.places.Pl)
    (hw : OverT D u w) : ∀ x ∈ Nlam D u w,
      Formalism.MainNotions.WeilJacquetShalikaLaw.ColGeTw T u (D.what₂.muAt w) w x (-((D.R.m : ℝ) * ET D u w)) := by sorry
