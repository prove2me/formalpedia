-- Prove2me | Theorems.hex_4c.hex_b1.Thm_PI_UnitaryGroupMassFormula_UJClassFin_rational_points_dense
-- name    : PI.UnitaryGroupMassFormula.UJClassFin.rational_points_dense
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T14:09:04.653829+00:00
-- url     : https://prove2.me/theorems/4cb16ced-9048-4df0-9c75-10e62c606f90
-- title:
--   UJClass Fin: rational points dense
-- statement:
--   The UJClass Fin construction uses the rational points dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitaryClassFiniteness/RationalPointsDense.lean#L79-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitaryClassFiniteness/RationalPointsDense.lean#L79-L148

import Definitions.hex_ba.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassFiniteness_IsIntegralOfIntOE
import Definitions.hex_d1.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassFiniteness_RationalPointsDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain
open scoped TensorProduct
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UJClassFin
open PI.UJClassFin
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {M : ℕ}

theorem PI.UnitaryGroupMassFormula.UJClassFin.rational_points_dense : RatDense := by sorry
