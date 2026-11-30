-- Prove2me | Theorems.hex_c8.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportIntA_pOf_le_of_two
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.TransportIntA.pOf_le_of_two
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:54:38.124621+00:00
-- url     : https://prove2.me/theorems/c8cb3515-11fd-4796-a353-4914993e0519
-- title:
--   Transport Int A: p Of le of two
-- statement:
--   The Transport Int A construction uses the p Of le of two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/TransportIntA.lean#L111-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/TransportIntA.lean#L111-L123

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.TransportIntA.pOf_le_of_two {n : ℕ} (ε ε' : Fin n → Bool) (H P P₀ : Matrix (Fin n) (Fin n) ℂ)
    (hP : Pᴴ * Formalism.REAL.Jm ε * P = H) (hP₀ : P₀ᴴ * Formalism.REAL.Jm ε' * P₀ = H) (h0 : IsUnit P₀.det) :
    pOf ε' ≤ pOf ε := by sorry
