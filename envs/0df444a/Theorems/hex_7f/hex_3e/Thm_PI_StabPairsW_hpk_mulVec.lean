-- Prove2me | Theorems.hex_7f.hex_3e.Thm_PI_StabPairsW_hpk_mulVec
-- name    : PI.StabPairsW.hpk_mulVec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T15:47:24.757539+00:00
-- url     : https://prove2.me/theorems/7f3e0ce9-7902-4bd7-ba4c-9ddac44900ea
-- title:
--   Stab Pairs W: hpk mul Vec
-- statement:
--   The Stab Pairs W construction uses the hpk mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerPairs/IsUnitDetOfMemGV.lean#L161-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerPairs/IsUnitDetOfMemGV.lean#L161-L170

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

theorem PI.StabPairsW.hpk_mulVec (v : Fin (2 * r + k + 1) → ℂ) (j : Fin (2 * r + k + 1)) :
    (Hpk k r *ᵥ v) j = (if j.val = r + k then -1 else 1) * v ⟨sgI k r j.val, sgI_lt j⟩ := by sorry
