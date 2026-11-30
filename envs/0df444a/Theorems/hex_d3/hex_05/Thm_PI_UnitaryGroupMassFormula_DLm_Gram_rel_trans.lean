-- Prove2me | Theorems.hex_d3.hex_05.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_rel_trans
-- name    : PI.UnitaryGroupMassFormula.DLm.Gram.rel_trans
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:55:59.080971+00:00
-- url     : https://prove2.me/theorems/d3051ea3-1c2a-53bf-b1a9-ec1c62569764
-- title:
--   Gram: rel trans
-- statement:
--   The Gram construction uses the rel trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/GfEqOfZhat.lean#L78-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/GfEqOfZhat.lean#L78-L84

import Definitions.hex_b7.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFdGramCut
import Definitions.hex_29.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_UnipotentHaarConjInvariant
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_9b.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_GfEqOfZhat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ}

theorem PI.UnitaryGroupMassFormula.DLm.Gram.rel_trans (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z') {a b c : B.Mat k r} (h1 : Rel z z' a b)
    (h2 : Rel z z' b c) : Rel z z' a c := by sorry
