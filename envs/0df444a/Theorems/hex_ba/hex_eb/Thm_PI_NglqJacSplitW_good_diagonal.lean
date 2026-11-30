-- Prove2me | Theorems.hex_ba.hex_eb.Thm_PI_NglqJacSplitW_good_diagonal
-- name    : PI.NglqJacSplitW.good_diagonal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T05:34:40.556956+00:00
-- url     : https://prove2.me/theorems/baebd3cc-c19d-5b7f-8220-c396b0ef07e4
-- title:
--   Nglq Jac Split W: good diagonal
-- statement:
--   The Nglq Jac Split W construction uses the good diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/JacobianTransvectionSplitting/GoodTransvection.lean#L114-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/JacobianTransvectionSplitting/GoodTransvection.lean#L114-L153

import Mathlib
import Definitions.hex_82.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JacobianTransvectionSplitting_FactorOneOfDiscrete
import Definitions.hex_f6.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JacobianTransvectionSplitting_GoodTransvection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal
open PI PI.NglqJacSplitW
variable {F : Type} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F] [T2Space F]
  [LocallyCompactSpace F] [SecondCountableTopology F]
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem PI.NglqJacSplitW.good_diagonal (hD : DiagOne) (D : ι → F) (hD0 : ∀ i, D i ≠ 0) : Good (diagonal D) := by sorry
