-- Prove2me | Theorems.hex_8e.hex_51.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_exists_frame
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.exists_frame
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T14:32:20.409486+00:00
-- url     : https://prove2.me/theorems/8e5101f4-0567-5855-a273-707aaaef4b29
-- title:
--   Base: exists frame
-- statement:
--   The Base construction uses the exists frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/BasePointPsiExpFormula.lean#L170-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/BasePointPsiExpFormula.lean#L170-L263

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_a4.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NChart
import Definitions.hex_d3.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_OneParameterSubgroups_ExistsCyclic
import Definitions.hex_fb.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_BasePointPsiExpFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS.Lap.Base.N
open Matrix Formalism.QuantumDeterminants Finset
open scoped Matrix.Norms.Operator
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.exists_frame (hk : 1 ≤ k) : ∃ P : Mat k r, Formalism.MainNotions.S.IsCayley k r (parEps k r) P ∧
    WCols k r P ∧ ∀ Y ∈ lieN (levF (levB k r)) (adjH (Hpk k r)),
      trace (dMat (dNode k r) * (P * Y * P⁻¹)) =
        ∑ a, (Y (eI k r a) (nxt k r a) - starRingEnd ℂ (Y (eI k r a) (nxt k r a))) := by sorry
