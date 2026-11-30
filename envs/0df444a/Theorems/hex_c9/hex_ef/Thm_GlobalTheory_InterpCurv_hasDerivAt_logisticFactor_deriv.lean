-- Prove2me | Theorems.hex_c9.hex_ef.Thm_GlobalTheory_InterpCurv_hasDerivAt_logisticFactor_deriv
-- name    : GlobalTheory.InterpCurv.hasDerivAt_logisticFactor_deriv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:53:15.944841+00:00
-- url     : https://prove2.me/theorems/c9efdabd-3b31-5632-9083-53751b561f38
-- title:
--   Interp Curv: has Deriv At logistic Factor deriv
-- statement:
--   The Interp Curv construction uses the has Deriv At logistic Factor deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightProfileDerivFormula.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightProfileDerivFormula.lean#L30-L39

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticFactorMem
import Definitions.hex_87.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightProfileDerivFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.InterpCurv

theorem GlobalTheory.InterpCurv.hasDerivAt_logisticFactor_deriv (κ L v : ℝ) :
    HasDerivAt (fun w => -κ * logisticFactor κ L w * (1 - logisticFactor κ L w))
      (κ ^ 2 * logisticFactor κ L v * (1 - logisticFactor κ L v) *
        (1 - 2 * logisticFactor κ L v)) v := by sorry
