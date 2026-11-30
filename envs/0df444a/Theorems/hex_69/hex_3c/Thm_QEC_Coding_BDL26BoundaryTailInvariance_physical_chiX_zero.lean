-- Prove2me | Theorems.hex_69.hex_3c.Thm_QEC_Coding_BDL26BoundaryTailInvariance_physical_chiX_zero
-- name    : QEC.Coding.BDL26BoundaryTailInvariance.physical_chiX_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T06:41:00.353043+00:00
-- url     : https://prove2.me/theorems/693c2e94-9f4e-4c02-a25e-d6c8849dcdec
-- title:
--   BDL26 Boundary Tail Invariance: physical chi X zero
-- statement:
--   The BDL26 Boundary Tail Invariance construction uses the physical chi X zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/BoundaryTailInvariance.lean#L357-L365
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/BoundaryTailInvariance.lean#L357-L365

import Definitions.hex_41.hex_68.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_ActualFailureReadout
import Definitions.hex_47.hex_f4.Def_QEC_Coding_FiniteAlternatingConstruction_RXCohomology
import Definitions.hex_74.hex_e6.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_BoundaryTailInvariance
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26BoundaryTailInvariance
open MultiscaleDecoder BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26DecodingGraph
open BDL26TannerLocalRegularity
open BDL26IndexedDecoder BDL26OwnerIncidenceMasks BDL26HistorySyndromeSensitivity
open BDL26HistoryErrorTelescoping BDL26HistoryLogicalResidual
open BDL26LocalizedHistoryErrorDescent BDL26RZMap1CoordinateBridge
open BDL26CSSHamiltonian BDL26ActualFailureReadout
open BDL26TransposedStoppedDecoder PauliSymplectic
open scoped Classical

theorem QEC.Coding.BDL26BoundaryTailInvariance.physical_chiX_zero (S : OddScale) (n : Nat) (u : BDL26TransposedStoppedDecoder.XSyndromeDomain S n)
    (q : Physical S (n+2)) (a : LevelIndex n) (p : V S n a)
    (hp : (SuffixData S n).family.coboundary0 a p=(snapshot S n u q a).word) :
    BDL26LogicalDefectProtection.chiX S n u q=0 := by sorry
