-- Prove2me | Theorems.hex_da.hex_5d.Thm_CMDeg_sigma_apply
-- name    : CMDeg.sigma_apply
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T00:39:24.289018+00:00
-- url     : https://prove2.me/theorems/da5dd533-f1b5-4ce8-a0f0-3c992c4c6ab0
-- title:
--   CMDeg: sigma apply
-- statement:
--   The CMDeg construction uses the sigma apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CMDegreeEquality/FinrankEqTwo.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CMDegreeEquality/FinrankEqTwo.lean#L15-L16

import Mathlib
import Definitions.hex_a4.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_MassRatio
import Definitions.hex_45.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMDegreeEquality_FinrankEqTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open CMDeg
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem CMDeg.sigma_apply (hfix : ∀ x : F, star (algebraMap F E x) = algebraMap F E x) (a : E) :
    sigma hfix a = star a := by sorry
