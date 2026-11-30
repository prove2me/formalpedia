-- Prove2me | Theorems.hex_4f.hex_23.Thm_Formalism_MainNotions_BesselDiscreteSeries_discrete_series_exists_of_fact
-- name    : Formalism.MainNotions.BesselDiscreteSeries.discrete_series_exists_of_fact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:05:00.437162+00:00
-- url     : https://prove2.me/theorems/4f23206b-f153-5a5a-aea4-38c52e2226c8
-- title:
--   Bessel Discrete Series: discrete series exists of fact
-- statement:
--   The Bessel Discrete Series construction uses the discrete series exists of fact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DiscreteSeriesExistence/ExistsG.lean#L5-L5
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DiscreteSeriesExistence/ExistsG.lean#L5-L5

import Definitions.hex_1c.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLitG
import Definitions.hex_d3.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesExistence_ExistsG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselDiscreteSeries

theorem Formalism.MainNotions.BesselDiscreteSeries.discrete_series_exists_of_fact [Fact Formalism.MainNotions.DiscreteSeriesWeylDimension.DiscreteSeriesExistsG] : Formalism.MainNotions.DiscreteSeriesWeylDimension.DiscreteSeriesExistsG := by sorry
