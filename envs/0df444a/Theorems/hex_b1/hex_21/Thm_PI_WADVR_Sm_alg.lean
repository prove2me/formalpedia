-- Prove2me | Theorems.hex_b1.hex_21.Thm_PI_WADVR_Sm_alg
-- name    : PI.WADVR.Sm.alg
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T04:10:59.249032+00:00
-- url     : https://prove2.me/theorems/b1214267-ee95-413a-8f90-163c582efb34
-- title:
--   Sm: alg
-- statement:
--   The Sm construction uses the alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeakApproximationDVR/SmOneOfNotIsUnit.lean#L40-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeakApproximationDVR/SmOneOfNotIsUnit.lean#L40-L40

import Mathlib
import Definitions.hex_b0.hex_49.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeakApproximationDVR_SmOneOfNotIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.WADVR
variable {W Q : Type*} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Q]
  [Algebra W Q] [IsFractionRing W Q]
variable {ϖ : W}

theorem PI.WADVR.Sm.alg (w : W) : Sm Q ϖ 0 (algebraMap W Q w) := by sorry
