-- Prove2me | Theorems.hex_8e.hex_a7.Thm_PI_ComplexConjugateDerivative_good_comp
-- name    : PI.ComplexConjugateDerivative.good_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T05:26:59.904065+00:00
-- url     : https://prove2.me/theorems/8ea716df-132f-44b5-93e4-6bac421141c2
-- title:
--   Complex Conjugate Derivative: good comp
-- statement:
--   The Complex Conjugate Derivative construction uses the good comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ChainRuleSecondOrder/SmoothClassInFiniteOrder.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ChainRuleSecondOrder/SmoothClassInFiniteOrder.lean#L23-L32

import Definitions.hex_af.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSecondOrder_HasDerivAtDOf
import Definitions.hex_fe.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSecondOrder_SmoothClassInFiniteOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open PI PI.ComplexConjugateDerivative
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem PI.ComplexConjugateDerivative.good_comp {Φ : (B.Mat k r → E) → (B.Mat k r → E)} (hΦ : Good Φ) {b : Bool} {X : B.Mat k r}
    (hX : B.inLie k r X) : Good (fun f => Φ (D b X f)) := by sorry
