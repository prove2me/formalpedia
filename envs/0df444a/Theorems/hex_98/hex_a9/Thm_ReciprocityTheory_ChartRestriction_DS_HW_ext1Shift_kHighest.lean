-- Prove2me | Theorems.hex_98.hex_a9.Thm_ReciprocityTheory_ChartRestriction_DS_HW_ext1Shift_kHighest
-- name    : ReciprocityTheory.ChartRestriction.DS.HW.ext1Shift_kHighest
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:29:46.083609+00:00
-- url     : https://prove2.me/theorems/98a9f2a8-d8d7-5209-8dde-8942f526fe90
-- title:
--   HW: ext1 Shift k Highest
-- statement:
--   The HW construction uses the ext1 Shift k Highest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/PRVComponents/TensorActionLieRelations.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/PRVComponents/TensorActionLieRelations.lean#L46-L50

import Definitions.hex_22.hex_60.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_HighestWeightDifferencesNat
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_29.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_KTypeIntDomStatement
import Definitions.hex_c0.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_TensorActionLieRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem ReciprocityTheory.ChartRestriction.DS.HW.ext1Shift_kHighest {F : Fin n → Fin n → Module.End ℂ V} {t μ : Fin n → ℝ} {p : V}
    (hp : Formalism.REAL.KHighest ε F μ p) : Formalism.REAL.KHighest ε (endomorphismFamilyShift F t) (μ + t) p := by sorry
