-- Prove2me | Theorems.hex_61.hex_4f.Thm_P2M_GlobalTheory_PullCoefDiff___eq_sum_cb80571ac8db
-- name    : P2M_GlobalTheory_PullCoefDiff___eq_sum_cb80571ac8db
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:19:12.223417+00:00
-- url     : https://prove2.me/theorems/614feb18-ff24-5050-859c-cae6a7779cec
-- title:
--   P2 M Global Theory Pull Coef Diff   eq sum cb80571ac8db: P2 M Global Theory Pull Coef Diff   eq sum cb80571ac8db
-- statement:
--   The P2 M Global Theory Pull Coef Diff   eq sum cb80571ac8db construction uses the P2 M Global Theory Pull Coef Diff   eq sum cb80571ac8db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableAtPullbackForm.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableAtPullbackForm.lean#L22-L26

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_08.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtPullbackForm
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

theorem P2M_GlobalTheory_PullCoefDiff___eq_sum_cb80571ac8db {m : ℕ} (u : Fin m ⊕ Fin m → ℂ) :
    ExteriorAlgebra.ι ℂ u = ∑ a, u (.inl a) • dz a + ∑ a, u (.inr a) • dzb a := by sorry

alias «GlobalTheory».«PullCoefDiff».«ι_eq_sum» := P2M_GlobalTheory_PullCoefDiff___eq_sum_cb80571ac8db
