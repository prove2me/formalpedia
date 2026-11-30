-- Prove2me | Theorems.hex_4e.hex_09.Thm_QEC_Coding_BDL26RXFaceEdgeTower_actual_Y_package
-- name    : QEC.Coding.BDL26RXFaceEdgeTower.actual_Y_package
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T10:44:10.340179+00:00
-- url     : https://prove2.me/theorems/4e099f86-5efe-4245-ae0f-f6f9b25ba0a7
-- title:
--   BDL26 RXFace Edge Tower: actual Y package
-- statement:
--   The BDL26 RXFace Edge Tower construction uses the actual Y package property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/RXFaceEdgeTower.lean#L607-L612
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/RXFaceEdgeTower.lean#L607-L612

import Definitions.hex_3f.hex_68.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_FirstZeroQVertexTower
import Definitions.hex_74.hex_e6.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_BoundaryTailInvariance
import Definitions.hex_f1.hex_40.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_RXFaceEdgeTower
import Theorems.hex_df.hex_c7.Thm_QEC_Coding_BDL26BoundaryTailInvariance_actual_Y_package
import Theorems.hex_51.hex_b2.Thm_QEC_Coding_BDL26FirstZeroEmptySuffix_actual_Y_package
import Theorems.hex_58.hex_4d.Thm_QEC_Coding_BDL26FirstZeroFaceEndpoint_actual_Y_package
import Theorems.hex_22.hex_e9.Thm_QEC_Coding_BDL26FirstZeroQVertexTower_actual_Y_package

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXFaceEdgeTower
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26DecodingGraph
open BDL26IndexedDecoder BDL26OwnerIncidenceMasks BDL26HistorySyndromeSensitivity
open BDL26HistoryErrorTelescoping BDL26HistoryLogicalResidual
open BDL26RZMap1CoordinateBridge BDL26RXLocalReplacement BDL26RZLocalReplacement
open BDL26LevelTwoCode BDL26LevelTwoDistance BDL26TannerLocalRegularity
open BDL26TransposedStoppedDecoder MultiscaleDecoder PauliSymplectic
open BDL26CSSHamiltonian BDL26ActualFailureReadout
open scoped Classical BigOperators
open QEC.Semantics BDL26PairedDecoderPhase

theorem QEC.Coding.BDL26RXFaceEdgeTower.actual_Y_package (S : OddScale) (n : Nat) (s : Visible S n)
    (q : Physical S (n+2)) (t : Tower S n q) (hs : firstReadout S n s.1=0) :
    CSSDaviesLocality.coupling q .y=Complex.I • (Qubit.localX q*Qubit.localZ q) ∧
    (BDL26CSSDaviesLocality.coupling S (n+2) q .y*BDL26PairedDecoderChannel.dressedZ S n-
      BDL26PairedDecoderChannel.dressedZ S n*BDL26CSSDaviesLocality.coupling S (n+2) q .y)*atom S n s=0 := by sorry
