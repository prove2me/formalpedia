-- Prove2me | Theorems.hex_6b.hex_bc.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_rel_of
-- name    : PI.UnitaryGroupMassFormula.DLm.Gram.rel_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:30:46.65123+00:00
-- url     : https://prove2.me/theorems/6bbcd6ff-cb05-5809-9914-7df5b96b5ce2
-- title:
--   Gram: rel of
-- statement:
--   The Gram construction uses the rel of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/GfEqOfZhat.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/GfEqOfZhat.lean#L36-L43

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

theorem PI.UnitaryGroupMassFormula.DLm.Gram.rel_of (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z') {a b x y : B.Mat k r} (hx : x ∈ C2.N0set k r z)
    (hy : y ∈ C2.N0set k r z') (hb : b = x * a * y) : Rel z z' a b := by sorry
