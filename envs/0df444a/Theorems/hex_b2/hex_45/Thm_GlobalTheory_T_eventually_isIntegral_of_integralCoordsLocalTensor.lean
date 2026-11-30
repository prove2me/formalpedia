-- Prove2me | Theorems.hex_b2.hex_45.Thm_GlobalTheory_T_eventually_isIntegral_of_integralCoordsLocalTensor
-- name    : GlobalTheory.T.eventually_isIntegral_of_integralCoordsLocalTensor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:34:41.716467+00:00
-- url     : https://prove2.me/theorems/b245592c-f605-5cae-84cd-0a841fa93e9e
-- title:
--   T: eventually is Integral of integral Coords Local Tensor
-- statement:
--   The T construction uses the eventually is Integral of integral Coords Local Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIsIntegralOfIntegralCoordsLocalTensorStatement.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIsIntegralOfIntegralCoordsLocalTensorStatement.lean#L10-L12

import Mathlib
import Definitions.hex_5a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIsIntegralOfIntegralCoordsLocalTensor
import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordL
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntCZero
import Definitions.hex_40.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIsIntegralOfIntegralCoordsLocalTensorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.AwayOrb GlobalTheory.FinClsLoc
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eventually_isIntegral_of_integralCoordsLocalTensor : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p), ∀ᶠ w : AwayP p in Filter.cofinite,
    ∀ x : w.1.adicCompletion ℚ ⊗[ℚ] G.C, IntC G w x → (∃ f : Polynomial (w.1.adicCompletion ℚ), f.Monic ∧ (∀ i, f.coeff i ∈ w.1.adicCompletionIntegers ℚ) ∧ Polynomial.aeval x f = 0) := by sorry
