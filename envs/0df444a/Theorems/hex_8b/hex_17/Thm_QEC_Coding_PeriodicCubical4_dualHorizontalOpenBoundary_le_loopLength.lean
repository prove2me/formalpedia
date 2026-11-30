-- Prove2me | Theorems.hex_8b.hex_17.Thm_QEC_Coding_PeriodicCubical4_dualHorizontalOpenBoundary_le_loopLength
-- name    : QEC.Coding.PeriodicCubical4.dualHorizontalOpenBoundary_le_loopLength
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T03:44:31.819848+00:00
-- url     : https://prove2.me/theorems/8b172e36-c7dd-4c89-b50b-3706c2764b51
-- title:
--   Periodic Cubical4: dual Horizontal Open Boundary le loop Length
-- statement:
--   The Periodic Cubical4 construction uses the dual Horizontal Open Boundary le loop Length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FourDimensionalToricCode/EnergyBarrierLowerBound.lean#L1164-L1174
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FourDimensionalToricCode/EnergyBarrierLowerBound.lean#L1164-L1174

import Definitions.hex_21.hex_7d.Def_QEC_Coding_FourDimensionalToricCode_MembraneSyndrome
import Definitions.hex_25.hex_08.Def_QEC_Coding_Stabilizer_PathEnergy
import Definitions.hex_68.hex_83.Def_QEC_Coding_FourDimensionalToricCode_EnergyBarrierLowerBound
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.PeriodicCubical4
open scoped Classical BigOperators
open PauliSymplectic
variable {L : Nat} [NeZero L] [Fact (1 < L)]

theorem QEC.Coding.PeriodicCubical4.dualHorizontalOpenBoundary_le_loopLength
    (m : Word (ZMod 2) (Plaquette L)) :
    HammingWeight (fun q : Fin L × Fin (L - 1) =>
      BinarySquare.horizontalDerivative (dualSquareProjection m) q.1 q.2) ≤
      dualLoopLength m := by sorry
