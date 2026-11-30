-- Prove2me | Theorems.hex_6e.hex_3e.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_TransportIntA_cayley_signature__db4393409781
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_TransportIntA_cayley_signature__db4393409781
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:53:42.752084+00:00
-- url     : https://prove2.me/theorems/6e3efa84-2b12-4244-8b60-740a973c1826
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Transport Int A cayley signature  db4393409781: P2 M Reciprocity Theory Chart Restriction DS Lap Transport Int A cayley signature  db4393409781
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Transport Int A cayley signature  db4393409781 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Transport Int A cayley signature  db4393409781 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/TransportIntA.lean#L125-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/TransportIntA.lean#L125-L134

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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_TransportIntA_cayley_signature__db4393409781 {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
    {P : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hP : Formalism.MainNotions.S.IsCayley k r ε P) : pOf ε = k + r ∧ qOf ε = r + 1 := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«TransportIntA».«cayley_signature'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_TransportIntA_cayley_signature__db4393409781
