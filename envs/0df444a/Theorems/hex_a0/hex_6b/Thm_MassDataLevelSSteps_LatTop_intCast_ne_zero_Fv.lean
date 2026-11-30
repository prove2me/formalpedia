-- Prove2me | Theorems.hex_a0.hex_6b.Thm_MassDataLevelSSteps_LatTop_intCast_ne_zero_Fv
-- name    : MassDataLevelSSteps.LatTop.intCast_ne_zero_Fv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:55:13.504258+00:00
-- url     : https://prove2.me/theorems/a06bce8f-25cc-52b6-91d8-0e06376feaed
-- title:
--   Lat Top: int Cast ne zero Fv
-- statement:
--   The Lat Top construction uses the int Cast ne zero Fv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/LatStab.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/LatStab.lean#L17-L19

import Mathlib
import Definitions.hex_69.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatTop
import Definitions.hex_66.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps MassDataLevelSSteps.LatTop
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets Matrix MeasureTheory NumberField IsDedekindDomain
  Topology PI.AdicCompletionValuation
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [FiniteDimensional F E] (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}

theorem MassDataLevelSSteps.LatTop.intCast_ne_zero_Fv {N : ℤ} (hN : N ≠ 0) : (N : Fv F v) ≠ 0 := by sorry
