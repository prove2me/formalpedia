-- Prove2me | Theorems.hex_af.hex_fb.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensor_action_unitary
-- name    : ReciprocityTheory.ChartRestriction.DS.HW.tensor_action_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:29:48.133069+00:00
-- url     : https://prove2.me/theorems/affb9bab-9f16-5ee4-889f-257fffb2af39
-- title:
--   HW: tensor action unitary
-- statement:
--   The HW construction uses the tensor action unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/PRVComponents/TensorActionLieRelations.lean#L136-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/PRVComponents/TensorActionLieRelations.lean#L136-L144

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

theorem ReciprocityTheory.ChartRestriction.DS.HW.tensor_action_unitary {A : Fin n → Fin n → Module.End ℂ V} (hA : Formalism.REAL.KUnit ε A)
    {D : Fin n → Fin n → Matrix ι ι ℂ} (hD : ∀ a b, ε a = ε b → D b a = (D a b)ᴴ) :
    Formalism.REAL.KUnit ε (tensAct A D) := by sorry
