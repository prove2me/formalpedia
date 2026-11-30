-- Prove2me | Theorems.hex_7f.hex_10.Thm_ReciprocityTheory_ChartRestriction_DS_cns_kt_weight_eq
-- name    : ReciprocityTheory.ChartRestriction.DS.cns_kt_weight_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T14:30:22.472243+00:00
-- url     : https://prove2.me/theorems/7f1067d3-63d7-5c1a-8720-e8d1de89d695
-- title:
--   DS: cns kt weight eq
-- statement:
--   The DS construction uses the cns kt weight eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/ConsumerC.lean#L23-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/ConsumerC.lean#L23-L35

import Definitions.hex_04.hex_fa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_CartanKType
import Definitions.hex_bd.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_ExpEntryHasDerivAt
import Definitions.hex_08.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_StdExpEntryHasDerivAt
import Definitions.hex_9a.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Unique
import Definitions.hex_a5.hex_80.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_TensRepB
import Definitions.hex_2f.hex_69.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousRepresentations_URepCompRed
import Definitions.hex_94.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Bridge
import Definitions.hex_76.hex_04.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_ConsumerC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.cns_kt_weight_eq {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {Λ₁ Λ₂ : Fin n → ℝ} {S₁ : Submodule ℂ H}
    (h₁ : Formalism.MainNotions.S.IsKTypeOf ε σ Λ₁ S₁) (h₂ : Formalism.MainNotions.S.IsKTypeOf ε σ Λ₂ ⊤) : Λ₁ = Λ₂ := by sorry
