-- Prove2me | Theorems.hex_87.hex_18.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_SchurOrthogonalityLemmas_spanW_scalar
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.SchurOrthogonalityLemmas.spanW_scalar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:09:12.197231+00:00
-- url     : https://prove2.me/theorems/8718dfd0-5c72-5a76-8ae8-8657610b3a04
-- title:
--   Schur Orthogonality Lemmas: span W scalar
-- statement:
--   The Schur Orthogonality Lemmas construction uses the span W scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/EqSmulHighestWeightOfIsWeight.lean#L208-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/EqSmulHighestWeightOfIsWeight.lean#L208-L223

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
variable (T : S7.KType ε Λ)

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.SchurOrthogonalityLemmas.spanW_scalar (hε : ∀ a : Fin (2 * r + k + 1), a.val < k → ε a = true) (θ : Fin (2 * r + k + 1) → ℝ)
    {x : T.V} (hx : x ∈ spanW (k := k) (r := r) T) :
    HW.torepSig T (dg (th2 θ)) x = Complex.exp (((∑ a, Λ a * th2 θ a : ℝ) : ℂ) * Complex.I) • x := by sorry
