-- Prove2me | Theorems.hex_d2.hex_41.Thm_PI_UnipApproxD_IntegersDenseFiniteAdeles_int_R
-- name    : PI.UnipApproxD.IntegersDenseFiniteAdeles.int_R
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:43:09.713318+00:00
-- url     : https://prove2.me/theorems/d2413b39-b85b-4e00-8a90-88d432c2773a
-- title:
--   Integers Dense Finite Adeles: int R
-- statement:
--   The Integers Dense Finite Adeles construction uses the int R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnipotentApproximation/AddDense.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnipotentApproximation/AddDense.lean#L24-L30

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

theorem PI.UnipApproxD.IntegersDenseFiniteAdeles.int_R (v : HeightOneSpectrum R) (r : R) :
    algebraMap K (v.adicCompletion K) (algebraMap R K r) ∈ v.adicCompletionIntegers K := by sorry
