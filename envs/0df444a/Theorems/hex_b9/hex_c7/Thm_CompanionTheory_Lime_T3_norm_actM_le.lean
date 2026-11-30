-- Prove2me | Theorems.hex_b9.hex_c7.Thm_CompanionTheory_Lime_T3_norm_actM_le
-- name    : CompanionTheory.Lime.T3.norm_actM_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T16:43:57.385329+00:00
-- url     : https://prove2.me/theorems/b9c7bc9a-1696-530a-9278-281ae5a801f2
-- title:
--   T3: norm act M le
-- statement:
--   The T3 construction uses the norm act M le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/OrbitDecayEstimates/CurveDerivativeDecay/KFiniteWordBoundIndefUnitary.lean#L38-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/OrbitDecayEstimates/CurveDerivativeDecay/KFiniteWordBoundIndefUnitary.lean#L38-L57

import Definitions.hex_0f.hex_f9.Def_Development_WeilBound_CoreStatements_BranchingTraces_HeBranching
import Definitions.hex_64.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EquivSigLamOfIsDS
import Definitions.hex_f0.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsLowK
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_e1.hex_b8.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_KFiniteWordBoundIndefUnitary
import Theorems.hex_be.hex_38.Thm_ReciprocityTheory_ChartRestriction_DS_norm_actM_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset ReciprocityTheory.ChartRestriction.DS
open scoped InnerProductSpace
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.T3
variable {n : ℕ} {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M}

theorem CompanionTheory.Lime.T3.norm_actM_le (X : Matrix (Fin n) (Fin n) ℂ) (hX : Formalism.REAL.hs X ≤ 1) (x : M) {C : ℝ} (hC : 0 ≤ C)
    (h : ∑ a, ∑ b, ‖E b a x‖ ^ 2 ≤ C ^ 2) : ‖actM E X x‖ ≤ C := by sorry
