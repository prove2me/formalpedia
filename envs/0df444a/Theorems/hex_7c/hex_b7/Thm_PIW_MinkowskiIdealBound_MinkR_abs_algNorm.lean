-- Prove2me | Theorems.hex_7c.hex_b7.Thm_PIW_MinkowskiIdealBound_MinkR_abs_algNorm
-- name    : PIW.MinkowskiIdealBound.MinkR.abs_algNorm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:22:56.95345+00:00
-- url     : https://prove2.me/theorems/7cb74d18-2e97-41f2-83e6-e0a0240bf766
-- title:
--   Mink R: abs alg Norm
-- statement:
--   The Mink R construction uses the abs alg Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MinkowskiIdealBound/MinkReal.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MinkowskiIdealBound/MinkReal.lean#L32-L40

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

theorem PIW.MinkowskiIdealBound.MinkR.abs_algNorm (x : mixedSpace F) : |Algebra.norm ℝ x| = mixedEmbedding.norm x := by sorry
