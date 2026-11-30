-- Prove2me | Theorems.hex_b1.hex_54.Thm_GlobalTheory_HasLogGrowth_tendsto_prod_mul
-- name    : GlobalTheory.HasLogGrowth.tendsto_prod_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:41:06.621881+00:00
-- url     : https://prove2.me/theorems/b154d254-4a74-44ae-be04-10814bf40124
-- title:
--   Has Log Growth: tendsto prod mul
-- statement:
--   The Has Log Growth construction uses the tendsto prod mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ContinuousNormMulOneAddAbsLogPow.lean#L66-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ContinuousNormMulOneAddAbsLogPow.lean#L66-L102

import Mathlib
import Definitions.hex_47.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SmulOneLeAndLeSmulOneIffEigenvalues
import Definitions.hex_b2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NeZeroOnHyperplaneOfEventuallyNeZero
import Definitions.hex_d4.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ContinuousNormMulOneAddAbsLogPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open Filter Metric Function Asymptotics
open scoped Topology

theorem GlobalTheory.HasLogGrowth.tendsto_prod_mul {κ X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    {S : Finset κ} {w : X → κ → ℂ} {U : Set X} (hU : IsOpen U) {f : X → ℂ}
    (hf : HasLogGrowth S w U f) {p : X} (hp : p ∈ U) (hB : p ∈ coordDivisor S w)
    (hw : ∀ j ∈ S, ContinuousAt (fun x => w x j) p) :
    Tendsto (fun x => (∏ j ∈ S, w x j) * f x) (𝓝 p) (𝓝 0) := by sorry
