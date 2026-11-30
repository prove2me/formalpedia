-- Prove2me | Theorems.hex_8f.hex_af.Thm_PI_StabPairsW_herm_Hpk_fvec_eq_ite
-- name    : PI.StabPairsW.herm_Hpk_fvec_eq_ite
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T15:47:12.002952+00:00
-- url     : https://prove2.me/theorems/8faf100e-d6b2-49bd-8d28-5e59e30a992a
-- title:
--   Stab Pairs W: herm Hpk fvec eq ite
-- statement:
--   The Stab Pairs W construction uses the herm Hpk fvec eq ite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerPairs/IsUnitDetOfMemGV.lean#L235-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerPairs/IsUnitDetOfMemGV.lean#L235-L245

import Mathlib
import Definitions.hex_e8.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerPairs_ConverseStep
import Definitions.hex_5b.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerPairs_IsUnitDetOfMemGV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.StabPairsW
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C2
variable {k r : ℕ}

theorem PI.StabPairsW.herm_Hpk_fvec_eq_ite (z : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z) (c : Fin (r + 1)) :
    herm (Hpk k r) (fvec k r z c) z = if c = Fin.last r then herm (Hpk k r) z z else 0 := by sorry
