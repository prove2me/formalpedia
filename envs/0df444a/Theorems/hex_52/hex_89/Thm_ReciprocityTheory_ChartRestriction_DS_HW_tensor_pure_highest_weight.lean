-- Prove2me | Theorems.hex_52.hex_89.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensor_pure_highest_weight
-- name    : ReciprocityTheory.ChartRestriction.DS.HW.tensor_pure_highest_weight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:29:26.743461+00:00
-- url     : https://prove2.me/theorems/5289f681-6b96-5e53-bf05-83fd7fa74662
-- title:
--   HW: tensor pure highest weight
-- statement:
--   The HW construction uses the tensor pure highest weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/PRVComponents/TensorActionLieRelations.lean#L146-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/PRVComponents/TensorActionLieRelations.lean#L146-L167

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

theorem ReciprocityTheory.ChartRestriction.DS.HW.tensor_pure_highest_weight {A : Fin n → Fin n → Module.End ℂ V} {D : Fin n → Fin n → Matrix ι ι ℂ}
    {μA μD : Fin n → ℝ} {p : V} {g : ι → ℂ} (hp : Formalism.REAL.KHighest ε A μA p)
    (hgw : ∀ a, D a a *ᵥ g = ((μD a : ℝ) : ℂ) • g) (hgh : ∀ a b, a < b → ε a = ε b → D a b *ᵥ g = 0) :
    Formalism.REAL.KHighest ε (tensAct A D) (μA + μD) (WithLp.toLp 2 (fun i => g i • p) : PiLp 2 (fun _ : ι => V)) := by sorry
