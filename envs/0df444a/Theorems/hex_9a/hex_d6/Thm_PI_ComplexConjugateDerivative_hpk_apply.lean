-- Prove2me | Theorems.hex_9a.hex_d6.Thm_PI_ComplexConjugateDerivative_hpk_apply
-- name    : PI.ComplexConjugateDerivative.hpk_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T05:26:08.682861+00:00
-- url     : https://prove2.me/theorems/9ad6b51d-6f79-5ea7-b617-01b7d9f9aca3
-- title:
--   Complex Conjugate Derivative: hpk apply
-- statement:
--   The Complex Conjugate Derivative construction uses the hpk apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ChainRuleSecondOrder/HasDerivAtDOf.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ChainRuleSecondOrder/HasDerivAtDOf.lean#L15-L20

import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_af.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSecondOrder_HasDerivAtDOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
noncomputable section
open PI PI.ComplexConjugateDerivative
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt
variable {k r : ℕ}

theorem PI.ComplexConjugateDerivative.hpk_apply (i l : Fin (2 * r + k + 1)) :
    Hpk k r i l = if l.val = sgI k r i.val then (if i.val = r + k then -1 else 1) else 0 := by sorry
