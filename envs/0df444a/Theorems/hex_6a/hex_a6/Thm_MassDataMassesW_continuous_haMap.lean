-- Prove2me | Theorems.hex_6a.hex_a6.Thm_MassDataMassesW_continuous_haMap
-- name    : MassDataMassesW.continuous_haMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:58:07.386407+00:00
-- url     : https://prove2.me/theorems/6aa67aae-b3af-52e8-a11e-37360681ab38
-- title:
--   Mass Data Masses W: continuous ha Map
-- statement:
--   The Mass Data Masses W construction uses the continuous ha Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/BcTensMapInclR.lean#L38-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/BcTensMapInclR.lean#L38-L60

import Mathlib
import Definitions.hex_b7.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_UnfAbs
import Definitions.hex_68.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_IsHermNDOfSetting
import Definitions.hex_2c.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_PosNear
import Definitions.hex_1f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_T2SpaceTensorProductFiniteExtension
import Definitions.hex_d6.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_BcTensMapInclR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Set
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal Pointwise Matrix
open MassDataMassesW
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (J : Matrix (Fin n) (Fin n) E)

theorem MassDataMassesW.continuous_haMap [FiniteDimensional F E] {R S : Type} [CommRing R] [Algebra F R] [TopologicalSpace R]
    [IsTopologicalRing R] [CommRing S] [Algebra F S] [TopologicalSpace S] [IsTopologicalRing S]
    (φ : R →ₐ[F] S) (hφ : Continuous φ) : Continuous (haMap σ J φ) := by sorry
