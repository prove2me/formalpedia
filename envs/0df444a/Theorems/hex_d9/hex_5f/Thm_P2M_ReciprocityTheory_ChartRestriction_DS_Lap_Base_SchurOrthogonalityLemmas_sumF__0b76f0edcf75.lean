-- Prove2me | Theorems.hex_d9.hex_5f.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_Base_SchurOrthogonalityLemmas_sumF__0b76f0edcf75
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_Base_SchurOrthogonalityLemmas_sumF__0b76f0edcf75
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:09:15.833396+00:00
-- url     : https://prove2.me/theorems/d95f6699-a156-54db-aec2-fcb329ac656d
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Base Schur Orthogonality Lemmas sum F  0b76f0edcf75: P2 M Reciprocity Theory Chart Restriction DS Lap Base Schur Orthogonality Lemmas sum F  0b76f0edcf
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Base Schur Orthogonality Lemmas sum F  0b76f0edcf75 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Base Schur Orthogonality Lemmas sum F  0b76f0edcf75 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/EqSmulHighestWeightOfIsWeight.lean#L92-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/EqSmulHighestWeightOfIsWeight.lean#L92-L100

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_61.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_UniqueU
import Definitions.hex_ce.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_KEConjTranspose
import Definitions.hex_77.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_EqSmulHighestWeightOfIsWeight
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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.SchurOrthogonalityLemmas
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {Λ : Fin (2 * r + k + 1) → ℝ}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_Base_SchurOrthogonalityLemmas_sumF__0b76f0edcf75 {M : Type*} [AddCommMonoid M] (f : Fin (2 * r + k + 1) → M)
    (hf : ∀ p : Fin (2 * r + k + 1), ¬ p.val < k → f p = 0) :
    ∑ p, f p = ∑ q : Fin k, f (fI k r q) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«Base».«SchurOrthogonalityLemmas».«sumF'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_Base_SchurOrthogonalityLemmas_sumF__0b76f0edcf75
