-- Prove2me | Theorems.hex_5c.hex_d7.Thm_polynomial_model_iso
-- name    : polynomial_model_iso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T15:04:26.983324+00:00
-- url     : https://prove2.me/theorems/5cd78790-c360-52a3-b1fc-e2f972ad2452
-- title:
--   polynomial model iso: polynomial model iso
-- statement:
--   The polynomial model iso construction uses the polynomial model iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/ModelIso.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/ModelIso.lean#L12-L13

import Definitions.hex_93.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialModelIsometry_Assembly
import Definitions.hex_c9.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialModelIsometry_PolyExt
import Definitions.hex_67.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialModelIsometry_TorusEigenvalueFormula
import Definitions.hex_82.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialModelIsometry_ModelMap
import Definitions.hex_8c.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialModelIsometry_DetSplit
import Definitions.hex_5e.hex_b2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwIrred
import Definitions.hex_2f.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ModelIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem polynomial_model_iso (hp : PI.PolyCoef) (hu : PI.UnitaryDense) : PI.ModelIso := by sorry
