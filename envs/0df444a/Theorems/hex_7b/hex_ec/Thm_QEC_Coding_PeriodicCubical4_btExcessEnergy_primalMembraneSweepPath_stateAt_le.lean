-- Prove2me | Theorems.hex_7b.hex_ec.Thm_QEC_Coding_PeriodicCubical4_btExcessEnergy_primalMembraneSweepPath_stateAt_le
-- name    : QEC.Coding.PeriodicCubical4.btExcessEnergy_primalMembraneSweepPath_stateAt_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T03:49:53.901488+00:00
-- url     : https://prove2.me/theorems/7becae2d-a595-4185-ad5b-4150fc1f7f12
-- title:
--   Periodic Cubical4: bt Excess Energy primal Membrane Sweep Path state At le
-- statement:
--   The Periodic Cubical4 construction uses the bt Excess Energy primal Membrane Sweep Path state At le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FourDimensionalToricCode/MembraneSweep.lean#L1027-L1060
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FourDimensionalToricCode/MembraneSweep.lean#L1027-L1060

import Definitions.hex_21.hex_7d.Def_QEC_Coding_FourDimensionalToricCode_MembraneSyndrome
import Definitions.hex_da.hex_8d.Def_QEC_Coding_Stabilizer_TwoDimensional_StripLogicalPath
import Definitions.hex_ed.hex_6e.Def_QEC_Coding_FourDimensionalToricCode_MembraneSweep
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.PeriodicCubical4
open scoped Classical BigOperators
open PauliSymplectic StabilizerCode.LocalStabilizerHamiltonian
variable {L : Nat} [NeZero L] [Fact (1 < L)]

theorem QEC.Coding.PeriodicCubical4.btExcessEnergy_primalMembraneSweepPath_stateAt_le
    (z w : ZMod L) (n : Nat)
    (hn : n ≤ (primalMembraneSweepPath z w).increments.length) :
    (toricHamiltonian (L := L)).btExcessEnergy
        ((primalMembraneSweepPath z w).stateAt n) ≤ 64 * L := by sorry
