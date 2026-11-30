-- Prove2me | Theorems.hex_bc.hex_e5.Thm_QEC_Coding_PeriodicCubical4_dualXYPureXLogicalClass_ne_zero
-- name    : QEC.Coding.PeriodicCubical4.dualXYPureXLogicalClass_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T04:45:58.125054+00:00
-- url     : https://prove2.me/theorems/bce51395-1047-40f7-addd-126c556b0163
-- title:
--   Periodic Cubical4: dual XYPure XLogical Class ne zero
-- statement:
--   The Periodic Cubical4 construction uses the dual XYPure XLogical Class ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FourDimensionalToricCode/LogicalSectors.lean#L339-L344
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FourDimensionalToricCode/LogicalSectors.lean#L339-L344

import Definitions.hex_70.hex_e2.Def_QEC_Coding_FourDimensionalToricCode_Hamiltonian
import Definitions.hex_73.hex_ea.Def_QEC_Coding_FourDimensionalToricCode_LogicalSectors
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.PeriodicCubical4
open scoped Classical BigOperators

theorem QEC.Coding.PeriodicCubical4.dualXYPureXLogicalClass_ne_zero {L : Nat} [NeZero L]
    (x₀ y₀ z₀ w₀ : ZMod L) :
    dualXYPureXLogicalClass x₀ y₀ ≠ 0 := by sorry
