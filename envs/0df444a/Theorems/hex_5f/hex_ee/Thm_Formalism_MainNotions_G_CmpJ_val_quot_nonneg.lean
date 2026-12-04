-- Prove2me | Theorems.hex_5f.hex_ee.Thm_Formalism_MainNotions_G_CmpJ_val_quot_nonneg
-- name    : Formalism.MainNotions.G.CmpJ.val_quot_nonneg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:20:44.709598+00:00
-- url     : https://prove2.me/theorems/5fee5ba2-daaf-5705-9068-f43f8d070e28
-- title:
--   Cmp J: val quot nonneg
-- statement:
--   The Cmp J construction uses the val quot nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/ComparisonZeroWeightBase.lean#L213-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/ComparisonZeroWeightBase.lean#L213-L223

import Definitions.hex_42.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageEq
import Definitions.hex_e8.hex_f0.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageOfSurj
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.L2.G.Cmp
variable {LL Kf O V W ι : Type} [Field LL] [Field Kf] [CommRing O] [Algebra O Kf] [AddCommGroup V] [Module LL V]
  [AddCommGroup W] [Module Kf W] [Module O W] [IsScalarTower O Kf W] {e : LL →+* Kf}

theorem Formalism.MainNotions.G.CmpJ.val_quot_nonneg (val : AddValuation LL (WithTop ℤ)) {a d : LL} (ha : a ≠ 0) (hle : val a ≤ val d) :
    0 ≤ val (a⁻¹ * d) := by sorry
