-- Prove2me | Theorems.hex_bd.hex_15.Thm_P2M_CompanionTheory_Lime_T3_nsq_nonneg__4d9c20a7f9c2
-- name    : P2M_CompanionTheory_Lime_T3_nsq_nonneg__4d9c20a7f9c2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:43:45.613852+00:00
-- url     : https://prove2.me/theorems/bd15e36f-48bb-54d9-a166-f8ab718e0755
-- title:
--   P2 M Companion Theory Lime T3 nsq nonneg  4d9c20a7f9c2: P2 M Companion Theory Lime T3 nsq nonneg  4d9c20a7f9c2
-- statement:
--   The P2 M Companion Theory Lime T3 nsq nonneg  4d9c20a7f9c2 construction uses the P2 M Companion Theory Lime T3 nsq nonneg  4d9c20a7f9c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/OrbitDecayEstimates/CurveDerivativeDecay/KFiniteWordBoundIndefUnitary.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/OrbitDecayEstimates/CurveDerivativeDecay/KFiniteWordBoundIndefUnitary.lean#L67-L69

import Definitions.hex_0f.hex_f9.Def_Development_WeilBound_CoreStatements_BranchingTraces_HeBranching
import Definitions.hex_64.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EquivSigLamOfIsDS
import Definitions.hex_f0.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsLowK
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_e1.hex_b8.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_KFiniteWordBoundIndefUnitary
import Theorems.hex_a4.hex_3e.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_nsq_nonneg__b8329bf5ba4b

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

theorem P2M_CompanionTheory_Lime_T3_nsq_nonneg__4d9c20a7f9c2 (u : Fin n → ℝ) : 0 ≤ nsq u := by sorry

alias «CompanionTheory».«Lime».«T3».«nsq_nonneg'» := P2M_CompanionTheory_Lime_T3_nsq_nonneg__4d9c20a7f9c2
