-- Prove2me | Theorems.hex_7a.hex_ec.Thm_GlobalTheory_PullCoefDiff_differentiableAt_repr_pull
-- name    : GlobalTheory.PullCoefDiff.differentiableAt_repr_pull
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:19:27.295597+00:00
-- url     : https://prove2.me/theorems/7aecedd7-f4ea-5108-bd55-50ff50d4e1cf
-- title:
--   Pull Coef Diff: differentiable At repr pull
-- statement:
--   The Pull Coef Diff construction uses the differentiable At repr pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableAtPullbackForm.lean#L28-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableAtPullbackForm.lean#L28-L48

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_08.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtPullbackForm
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Set Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory.CxForm
open scoped ComplexConjugate ContDiff
open GlobalTheory GlobalTheory.PullCoefDiff

theorem GlobalTheory.PullCoefDiff.differentiableAt_repr_pull {n m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → V n →L[ℂ] V m} {v : E} (hL : ∀ b a, DifferentiableAt ℝ (fun x => L x (coordVec b) a) v)
    (θ : Alt m) (S : Finset (Fin (n + n))) :
    DifferentiableAt ℝ (fun x => (bas n).repr (pull (L x) θ) S) v := by sorry
