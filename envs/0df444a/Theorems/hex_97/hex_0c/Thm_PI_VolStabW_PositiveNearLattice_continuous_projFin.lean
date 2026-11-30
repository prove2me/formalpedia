-- Prove2me | Theorems.hex_97.hex_0c.Thm_PI_VolStabW_PositiveNearLattice_continuous_projFin
-- name    : PI.VolStabW.PositiveNearLattice.continuous_projFin
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T01:11:00.988425+00:00
-- url     : https://prove2.me/theorems/970c0369-421f-470c-95ed-2aec370d6768
-- title:
--   Positive Near Lattice: continuous proj Fin
-- statement:
--   The Positive Near Lattice construction uses the continuous proj Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeilStabilizerVolume/PosNear.lean#L162-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeilStabilizerVolume/PosNear.lean#L162-L166

import Mathlib
import Definitions.hex_2a.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_VolStabFromSWW
import Definitions.hex_1f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_T2SpaceTensorProductFiniteExtension
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_f9.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_PosNear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabW
open PI.VolStabW.PositiveNearLattice
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
variable [FiniteDimensional F E] {d : ℕ} (b : Module.Basis (Fin d) F E)
include b

theorem PI.VolStabW.PositiveNearLattice.continuous_projFin {M a : ℕ} :
    Continuous (projFin (F := F) (E := E) (M := M) (n := a)) := by sorry
