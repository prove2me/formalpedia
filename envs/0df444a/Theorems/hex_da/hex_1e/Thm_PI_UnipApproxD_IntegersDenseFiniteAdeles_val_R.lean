-- Prove2me | Theorems.hex_da.hex_1e.Thm_PI_UnipApproxD_IntegersDenseFiniteAdeles_val_R
-- name    : PI.UnipApproxD.IntegersDenseFiniteAdeles.val_R
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:42:59.104438+00:00
-- url     : https://prove2.me/theorems/da1e054e-6e52-42a6-a27b-f02b33874c76
-- title:
--   Integers Dense Finite Adeles: val R
-- statement:
--   The Integers Dense Finite Adeles construction uses the val R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnipotentApproximation/AddDense.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnipotentApproximation/AddDense.lean#L32-L38

import Mathlib
import Definitions.hex_c9.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentApproximation_MemZeroLocusGLIff
import Definitions.hex_91.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentApproximation_AddDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnipApproxD PI.UnipApproxD.IntegersDenseFiniteAdeles
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

theorem PI.UnipApproxD.IntegersDenseFiniteAdeles.val_R (v : HeightOneSpectrum R) (r : R) :
    Valued.v (algebraMap K (v.adicCompletion K) (algebraMap R K r)) = v.intValuation r := by sorry
