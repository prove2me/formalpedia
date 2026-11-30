-- Prove2me | Theorems.hex_ce.hex_84.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportIntA_pOf_le_of_conj
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.TransportIntA.pOf_le_of_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:02:49.847652+00:00
-- url     : https://prove2.me/theorems/ce845325-49d0-5b0e-823b-7c1476ecd2ae
-- title:
--   Transport Int A: p Of le of conj
-- statement:
--   The Transport Int A construction uses the p Of le of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/TransportIntA.lean#L53-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/TransportIntA.lean#L53-L109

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.TransportIntA.pOf_le_of_conj {n : ℕ} (ε ε' : Fin n → Bool) (Q : Matrix (Fin n) (Fin n) ℂ)
    (hQ : Qᴴ * Formalism.REAL.Jm ε * Q = Formalism.REAL.Jm ε') : pOf ε' ≤ pOf ε := by sorry
