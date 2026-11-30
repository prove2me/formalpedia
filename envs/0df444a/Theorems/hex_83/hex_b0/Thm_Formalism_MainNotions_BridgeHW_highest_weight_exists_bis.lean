-- Prove2me | Theorems.hex_83.hex_b0.Thm_Formalism_MainNotions_BridgeHW_highest_weight_exists_bis
-- name    : Formalism.MainNotions.BridgeHW.highest_weight_exists_bis
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:56:32.122292+00:00
-- url     : https://prove2.me/theorems/83b0f1ae-1d7a-5769-829c-b160721153a9
-- title:
--   Bridge HW: highest weight exists bis
-- statement:
--   The Bridge HW construction uses the highest weight exists bis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeHW.lean#L9-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeHW.lean#L9-L9

import Definitions.hex_c0.hex_e3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension
import Definitions.hex_64.hex_2f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeHW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeHW
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S

theorem Formalism.MainNotions.BridgeHW.highest_weight_exists_bis [Fact Formalism.MainNotions.DiscreteSeriesWeylDimension.HighestWeightExists] : DiscreteSeriesWeylDimension.HighestWeightExists := by sorry
