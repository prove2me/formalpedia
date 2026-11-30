-- Prove2me | Theorems.hex_89.hex_96.Thm_QEC_Coding_PeriodicCubical4_primalVerticalOpenBoundary_le_loopLength
-- name    : QEC.Coding.PeriodicCubical4.primalVerticalOpenBoundary_le_loopLength
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T03:42:15.394231+00:00
-- url     : https://prove2.me/theorems/8996a83d-cd14-40cd-8870-50ac1bc98152
-- title:
--   Periodic Cubical4: primal Vertical Open Boundary le loop Length
-- statement:
--   The Periodic Cubical4 construction uses the primal Vertical Open Boundary le loop Length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FourDimensionalToricCode/EnergyBarrierLowerBound.lean#L929-L939
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FourDimensionalToricCode/EnergyBarrierLowerBound.lean#L929-L939

import Definitions.hex_21.hex_7d.Def_QEC_Coding_FourDimensionalToricCode_MembraneSyndrome
import Definitions.hex_25.hex_08.Def_QEC_Coding_Stabilizer_PathEnergy
import Definitions.hex_68.hex_83.Def_QEC_Coding_FourDimensionalToricCode_EnergyBarrierLowerBound
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.PeriodicCubical4
open scoped Classical BigOperators
open PauliSymplectic
variable {L : Nat} [NeZero L] [Fact (1 < L)]

theorem QEC.Coding.PeriodicCubical4.primalVerticalOpenBoundary_le_loopLength
    (m : Word (ZMod 2) (Plaquette L)) :
    HammingWeight (fun q : Fin L × Fin (L - 1) =>
      BinarySquare.verticalDerivative (primalSquareProjection m) q.1 q.2) ≤
      primalLoopLength m := by sorry
