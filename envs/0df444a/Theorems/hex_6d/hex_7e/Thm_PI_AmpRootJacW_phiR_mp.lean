-- Prove2me | Theorems.hex_6d.hex_7e.Thm_PI_AmpRootJacW_phiR_mp
-- name    : PI.AmpRootJacW.phiR_mp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:50:46.090135+00:00
-- url     : https://prove2.me/theorems/6d7ec793-43a9-48e2-aba8-f8893d0090fa
-- title:
--   Amp Root Jac W: phi R mp
-- statement:
--   The Amp Root Jac W construction uses the phi R mp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupJacobian/ContinuousRootCoords.lean#L127-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupJacobian/ContinuousRootCoords.lean#L127-L128

import Definitions.hex_11.hex_fd.Def_Formalism_PeriodIntegrals_AmpRoot
import Definitions.hex_89.hex_9e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_SUpPowEqZero
import Definitions.hex_55.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_BlkLt
import Definitions.hex_f2.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_ContinuousRootCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
open PI PI.AmpRootJacW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}

theorem PI.AmpRootJacW.phiR_mp (p : Point ℂ (r + 1)) : MeasurePreserving (phiR p) volume volume := by sorry
