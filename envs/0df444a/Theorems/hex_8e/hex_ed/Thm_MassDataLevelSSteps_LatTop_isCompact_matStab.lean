-- Prove2me | Theorems.hex_8e.hex_ed.Thm_MassDataLevelSSteps_LatTop_isCompact_matStab
-- name    : MassDataLevelSSteps.LatTop.isCompact_matStab
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:55:14.562532+00:00
-- url     : https://prove2.me/theorems/8eed007e-a591-51b1-a179-829bab269e6c
-- title:
--   Lat Top: is Compact mat Stab
-- statement:
--   The Lat Top construction uses the is Compact mat Stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/LatStab.lean#L114-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/LatStab.lean#L114-L130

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
variable {A : Type} [Ring A] [TopologicalSpace A] [IsTopologicalRing A] {n : ℕ}

theorem MassDataLevelSSteps.LatTop.isCompact_matStab {K : Type} [Field K] [Module K A] [SMulCommClass K A A]
    [ContinuousConstSMul K A] {M : Set (Fin n → A)} (hc : IsCompact M) (hcl : IsClosed M) (c : K)
    (hc0 : c ≠ 0) (hcol : ∀ j, c • (Pi.single j 1 : Fin n → A) ∈ M) : IsCompact (matStab M) := by sorry
