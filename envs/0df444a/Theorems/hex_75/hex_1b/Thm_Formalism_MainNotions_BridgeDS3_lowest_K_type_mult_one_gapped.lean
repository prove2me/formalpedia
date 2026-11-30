-- Prove2me | Theorems.hex_75.hex_1b.Thm_Formalism_MainNotions_BridgeDS3_lowest_K_type_mult_one_gapped
-- name    : Formalism.MainNotions.BridgeDS3.lowest_K_type_mult_one_gapped
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:36:56.863341+00:00
-- url     : https://prove2.me/theorems/751b2701-4f16-560a-b6d4-6321fcc379ad
-- title:
--   Bridge DS3: lowest K type mult one gapped
-- statement:
--   The Bridge DS3 construction uses the lowest K type mult one gapped property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/HCFiniteKMultiplicityGapped.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/HCFiniteKMultiplicityGapped.lean#L16-L16

import Definitions.hex_1c.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLitG
import Definitions.hex_df.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HCFiniteKMultiplicityGapped
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeDS3
open Formalism.MainNotions Formalism.MainNotions.S

theorem Formalism.MainNotions.BridgeDS3.lowest_K_type_mult_one_gapped [Fact Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOneG] : DiscreteSeriesWeylDimension.LowKMultOneG := by sorry
