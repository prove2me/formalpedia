-- Prove2me | Theorems.hex_d0.hex_0d.Thm_Formalism_MainNotions_BesselDiscreteSeries_lowest_K_type_mult_one_of_gaps
-- name    : Formalism.MainNotions.BesselDiscreteSeries.lowest_K_type_mult_one_of_gaps
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:48:26.400791+00:00
-- url     : https://prove2.me/theorems/d00dc20e-cc35-54b7-bfb9-e48bb340b4d0
-- title:
--   Bessel Discrete Series: lowest K type mult one of gaps
-- statement:
--   The Bessel Discrete Series construction uses the lowest K type mult one of gaps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DiscreteSeriesExistence/LowKMultOneG.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DiscreteSeriesExistence/LowKMultOneG.lean#L6-L7

import Definitions.hex_1c.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLitG
import Definitions.hex_a4.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DiscreteSeriesUniqueLargeGap
import Definitions.hex_f9.hex_b8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesExistence_LowKMultOneG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselDiscreteSeries

theorem Formalism.MainNotions.BesselDiscreteSeries.lowest_K_type_mult_one_of_gaps : Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOneG := by sorry
