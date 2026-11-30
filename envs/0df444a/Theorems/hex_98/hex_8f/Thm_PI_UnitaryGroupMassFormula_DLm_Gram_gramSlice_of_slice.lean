-- Prove2me | Theorems.hex_98.hex_8f.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_gramSlice_of_slice
-- name    : PI.UnitaryGroupMassFormula.DLm.Gram.gramSlice_of_slice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:55:56.282001+00:00
-- url     : https://prove2.me/theorems/988f8a65-facf-5f53-a6ae-773dda2757a2
-- title:
--   Gram: gram Slice of slice
-- statement:
--   The Gram construction uses the gram Slice of slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/GsFrCut.lean#L83-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/GsFrCut.lean#L83-L83

import Definitions.hex_0a.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PGsWitt
import Definitions.hex_2c.hex_76.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_GsFrCut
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

theorem PI.UnitaryGroupMassFormula.DLm.Gram.gramSlice_of_slice (hS : GsSliceP) : GramSlice := by sorry
