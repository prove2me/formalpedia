-- Prove2me | Theorems.hex_b3.hex_b1.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensor_action_lie_relations
-- name    : ReciprocityTheory.ChartRestriction.DS.HW.tensor_action_lie_relations
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:29:45.803771+00:00
-- url     : https://prove2.me/theorems/b3b187ef-c0a2-5331-84d7-ece91f89803d
-- title:
--   HW: tensor action lie relations
-- statement:
--   The HW construction uses the tensor action lie relations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/PRVComponents/TensorActionLieRelations.lean#L112-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/PRVComponents/TensorActionLieRelations.lean#L112-L134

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
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]

theorem ReciprocityTheory.ChartRestriction.DS.HW.tensor_action_lie_relations [DecidableEq ι] {A : Fin n → Fin n → Module.End ℂ V} {D : Fin n → Fin n → Matrix ι ι ℂ}
    (hA : Formalism.REAL.KRel ε A) (hD : Formalism.REAL.KRel ε D) : Formalism.REAL.KRel ε (tensAct A D) := by sorry
