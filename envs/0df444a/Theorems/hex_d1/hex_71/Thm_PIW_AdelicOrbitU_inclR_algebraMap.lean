-- Prove2me | Theorems.hex_d1.hex_71.Thm_PIW_AdelicOrbitU_inclR_algebraMap
-- name    : PIW.AdelicOrbitU.inclR_algebraMap
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T05:59:56.850265+00:00
-- url     : https://prove2.me/theorems/d1713f9a-f1a6-4d99-b37c-a4d43b027730
-- title:
--   Adelic Orbit U: incl R algebra Map
-- statement:
--   The Adelic Orbit U construction uses the incl R algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AdelicUnitaryOrbits/InclRAlgebraMap.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AdelicUnitaryOrbits/InclRAlgebraMap.lean#L41-L43

import Mathlib
import Definitions.hex_41.hex_16.Def_Formalism_PeriodIntegrals_AdelicOrbitU
import Definitions.hex_ed.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnitaryOrbits_UnitChoice
import Definitions.hex_4a.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnitaryOrbits_InclRAlgebraMap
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem PIW.AdelicOrbitU.inclR_algebraMap (R : Type) [CommRing R] [Algebra F R] (b : F) :
    inclR R (algebraMap F E b) = algebraMap F (R ⊗[F] E) b := by sorry
