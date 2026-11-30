-- Prove2me | Theorems.hex_9e.hex_d5.Thm_GlobalTheory_isUnitMulMonomialOn_of_ne_zero
-- name    : GlobalTheory.isUnitMulMonomialOn_of_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:45:57.764499+00:00
-- url     : https://prove2.me/theorems/9ed519cd-093f-4b19-a910-ce76f3821332
-- title:
--   Global Theory: is Unit Mul Monomial On of ne zero
-- statement:
--   The Global Theory construction uses the is Unit Mul Monomial On of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/NeZeroOnHyperplaneOfEventuallyNeZero.lean#L247-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/NeZeroOnHyperplaneOfEventuallyNeZero.lean#L247-L257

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

theorem GlobalTheory.isUnitMulMonomialOn_of_ne_zero {ι κ : Type*} [Fintype ι] {S' : Finset ι} {r : ι → ℝ}
    {S : Finset κ} {v : (ι → ℂ) → κ → ℂ}
    (hv : ∀ j ∈ S, DifferentiableOn ℂ (fun z => v z j) (univ.pi fun i => Metric.ball 0 (r i)))
    (h0 : ∀ z ∈ univ.pi fun i => Metric.ball (0 : ℂ) (r i),
      z ∉ coordDivisor S' id → z ∉ coordDivisor S v) :
    IsUnitMulMonomialOn S v S' id (univ.pi fun i => Metric.ball 0 (r i)) := by sorry
