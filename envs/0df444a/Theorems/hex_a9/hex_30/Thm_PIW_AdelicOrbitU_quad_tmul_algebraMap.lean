-- Prove2me | Theorems.hex_a9.hex_30.Thm_PIW_AdelicOrbitU_quad_tmul_algebraMap
-- name    : PIW.AdelicOrbitU.quad_tmul_algebraMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T05:48:15.948691+00:00
-- url     : https://prove2.me/theorems/a930ce30-f078-4bd6-bc0b-d6b266e22a93
-- title:
--   Adelic Orbit U: quad tmul algebra Map
-- statement:
--   The Adelic Orbit U construction uses the quad tmul algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AdelicUnitaryOrbits/QuadFiniteDimensional.lean#L196-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AdelicUnitaryOrbits/QuadFiniteDimensional.lean#L196-L199

import Mathlib
import Definitions.hex_41.hex_16.Def_Formalism_PeriodIntegrals_AdelicOrbitU
import Definitions.hex_b7.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnitaryOrbits_QuadFiniteDimensional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.AdelicOrbitU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)
  (h2 : Module.finrank F E = 2) {θ : E} (hli : LinearIndependent F ![(1 : E), θ])
  (R : Type) [CommRing R] [Algebra F R]

theorem PIW.AdelicOrbitU.quad_tmul_algebraMap (x : R) (d : F) :
    x ⊗ₜ[F] (algebraMap F E d) = (algebraMap F R d * x) ⊗ₜ[F] (1 : E) := by sorry
