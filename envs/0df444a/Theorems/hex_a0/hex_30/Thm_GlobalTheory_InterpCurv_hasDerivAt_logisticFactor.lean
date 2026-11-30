-- Prove2me | Theorems.hex_a0.hex_30.Thm_GlobalTheory_InterpCurv_hasDerivAt_logisticFactor
-- name    : GlobalTheory.InterpCurv.hasDerivAt_logisticFactor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:53:45.836798+00:00
-- url     : https://prove2.me/theorems/a030b29a-415e-43a7-bdd3-28787f5f3009
-- title:
--   Interp Curv: has Deriv At logistic Factor
-- statement:
--   The Interp Curv construction uses the has Deriv At logistic Factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightProfileDerivFormula.lean#L11-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightProfileDerivFormula.lean#L11-L28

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

theorem GlobalTheory.InterpCurv.hasDerivAt_logisticFactor (κ L v : ℝ) :
    HasDerivAt (logisticFactor κ L)
      (-κ * logisticFactor κ L v * (1 - logisticFactor κ L v)) v := by sorry
