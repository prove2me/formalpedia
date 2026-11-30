-- Prove2me | Theorems.hex_d9.hex_d9.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportIntA_extL_injective
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.TransportIntA.extL_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:53:54.306583+00:00
-- url     : https://prove2.me/theorems/d9d98d8d-c132-4f06-aa37-e611d90a05ae
-- title:
--   Transport Int A: ext L injective
-- statement:
--   The Transport Int A construction uses the ext L injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/TransportIntA.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/TransportIntA.lean#L21-L25

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_42.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_IsInfUnitary
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_5c.hex_4b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportIntA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.TransportIntA

theorem ReciprocityTheory.ChartRestriction.DS.Lap.TransportIntA.extL_injective {n : ℕ} (p : Fin n → Prop) [DecidablePred p] : Function.Injective (extL p) := by sorry
