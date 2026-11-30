-- Prove2me | Theorems.hex_8b.hex_05.Thm_Formalism_MainNotions_DIV_HookProducts_Row4_gainD_sum_le
-- name    : Formalism.MainNotions.DIV.HookProducts.Row4.gainD_sum_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:51:36.967938+00:00
-- url     : https://prove2.me/theorems/8b058da8-fc25-49be-a88c-4c16302627b0
-- title:
--   Row4: gain D sum le
-- statement:
--   The Row4 construction uses the gain D sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/CardLiftsEq.lean#L39-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/CardLiftsEq.lean#L39-L68

import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_43.hex_3d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_CardLiftsEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.Row4
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeightDegreeSizes
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.DIV.HookProducts.Row4.gainD_sum_le (P : ParameterChoice' D L) (X : Inst D L) (K : Consts) (hK : K.Nonneg)
    (hF : ∀ w, ParametersFill X K w) (w : D.what₂.places.Pl) :
    ∑ j ∈ SizeData₂.lifts D, L.gainD j w ≤ gB L (D.what₂.places.resChar w) := by sorry
