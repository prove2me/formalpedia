-- Prove2me | Theorems.hex_a0.hex_7c.Thm_ReciprocityTheory_ChartRestriction_DS_hsOp_ge_integral
-- name    : ReciprocityTheory.ChartRestriction.DS.hsOp_ge_integral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:44:50.521065+00:00
-- url     : https://prove2.me/theorems/a07c21dd-982a-5d01-b783-b793fdfde28c
-- title:
--   DS: hs Op ge integral
-- statement:
--   The DS construction uses the hs Op ge integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/SumNormAdjointSqEqHsOp.lean#L52-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/SumNormAdjointSqEqHsOp.lean#L52-L82

import Definitions.hex_da.hex_6d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_SumInnerBasisSqEqAdjoint
import Definitions.hex_70.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PBridge
import Definitions.hex_0f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_IntegrableOfContinuousCompact
import Definitions.hex_8b.hex_f6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_SumNormAdjointSqEqHsOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.hsOp_ge_integral {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ) (A : T.V →L[ℂ] T.V) :
    (Module.finrank ℂ T.V : ℝ) * ∫ k, ‖⟪T.op k T.w, A (T.op k T.w)⟫_ℂ‖ ^ 2 ∂(dk ε) ≤ hsOp A := by sorry
