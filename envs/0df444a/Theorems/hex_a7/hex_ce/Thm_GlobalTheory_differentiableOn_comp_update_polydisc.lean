-- Prove2me | Theorems.hex_a7.hex_ce.Thm_GlobalTheory_differentiableOn_comp_update_polydisc
-- name    : GlobalTheory.differentiableOn_comp_update_polydisc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:26:31.603023+00:00
-- url     : https://prove2.me/theorems/a7ce8b3a-ac27-40c0-8e6f-9143aab2476c
-- title:
--   Global Theory: differentiable On comp update polydisc
-- statement:
--   The Global Theory construction uses the differentiable On comp update polydisc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/NeZeroOnHyperplaneOfEventuallyNeZero.lean#L105-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/NeZeroOnHyperplaneOfEventuallyNeZero.lean#L105-L110

import Mathlib
import Definitions.hex_47.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SmulOneLeAndLeSmulOneIffEigenvalues
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NeZeroOnHyperplaneOfEventuallyNeZero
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
open Filter Metric Function
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℝ}

theorem GlobalTheory.differentiableOn_comp_update_polydisc {f : (ι → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (univ.pi fun j => ball 0 (r j))) (i : ι) {z : ι → ℂ}
    (hz : z ∈ univ.pi fun j => ball (0 : ℂ) (r j)) :
    DifferentiableOn ℂ (fun t => f (update z i t)) (ball 0 (r i)) := by sorry
