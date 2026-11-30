-- Prove2me | Theorems.hex_51.hex_c6.Thm_PIW_MinkowskiIdealBound_MinkR_normAtPlace_ringEquiv
-- name    : PIW.MinkowskiIdealBound.MinkR.normAtPlace_ringEquiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:22:55.832293+00:00
-- url     : https://prove2.me/theorems/51c647a0-7abc-59f5-9bd3-6dacbae5f74a
-- title:
--   Mink R: norm At Place ring Equiv
-- statement:
--   The Mink R construction uses the norm At Place ring Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MinkowskiIdealBound/MinkReal.lean#L42-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MinkowskiIdealBound/MinkReal.lean#L42-L51

import Mathlib
import Definitions.hex_7e.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiIdealBound_VecNormNonneg
import Definitions.hex_d5.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiIdealBound_MinkReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory Module
open scoped Pointwise
noncomputable section
open PIW PIW.MinkowskiIdealBound PIW.MinkowskiIdealBound.MinkR
open scoped Classical
variable {F : Type} [Field F] [NumberField F]

theorem PIW.MinkowskiIdealBound.MinkR.normAtPlace_ringEquiv (y : InfiniteAdeleRing F) (w : InfinitePlace F) :
    normAtPlace w (InfiniteAdeleRing.ringEquiv_mixedSpace F y) = ‖y w‖ := by sorry
