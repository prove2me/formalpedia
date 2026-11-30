-- Prove2me | Theorems.hex_87.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_act_bound
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.act_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T14:32:25.156999+00:00
-- url     : https://prove2.me/theorems/87f6f6b5-316f-539d-bbcd-ea8a3b109756
-- title:
--   Base: act bound
-- statement:
--   The Base construction uses the act bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/MatrixCoeffBoundsImplyBound.lean#L46-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/MatrixCoeffBoundsImplyBound.lean#L46-L67

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_54.hex_e6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_OneParameterSubgroups_OneParam
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_ConjTransposeEqOfInG
import Definitions.hex_30.hex_d8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_MatrixCoeffBoundsImplyBound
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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.act_bound {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (E : Fin n → Fin n → Module.End ℂ M) (w : M) (d : Fin n → ℝ) (t C : ℝ)
    (X : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ a b, X a b ≠ 0 → ‖E a b w - (if a = b then (((t * d a : ℝ)) : ℂ) else 0) • w‖ ≤ C) :
    ‖actM E X w - ((t : ℂ) * trace (dMat d * X)) • w‖ ≤ C * l1 X := by sorry
