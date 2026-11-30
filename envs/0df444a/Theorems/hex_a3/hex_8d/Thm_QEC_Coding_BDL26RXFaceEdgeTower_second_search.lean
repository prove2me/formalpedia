-- Prove2me | Theorems.hex_a3.hex_8d.Thm_QEC_Coding_BDL26RXFaceEdgeTower_second_search
-- name    : QEC.Coding.BDL26RXFaceEdgeTower.second_search
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T09:58:35.7741+00:00
-- url     : https://prove2.me/theorems/a38dc3a0-0c3b-4f63-a5f6-17a5b6bad45f
-- title:
--   BDL26 RXFace Edge Tower: second search
-- statement:
--   The unchanged original first table search succeeds on the actual SECOND input.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/RXFaceEdgeTower.lean#L444-L449
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/RXFaceEdgeTower.lean#L444-L449

import Definitions.hex_3f.hex_68.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_FirstZeroQVertexTower
import Definitions.hex_74.hex_e6.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_BoundaryTailInvariance
import Definitions.hex_f1.hex_40.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_RXFaceEdgeTower
import Theorems.hex_80.hex_66.Thm_QEC_Coding_BDL26FirstZeroEmptySuffix_second_search
import Theorems.hex_37.hex_ed.Thm_QEC_Coding_BDL26FirstZeroFaceEndpoint_second_search
import Theorems.hex_fb.hex_b9.Thm_QEC_Coding_BDL26FirstZeroQVertexTower_second_search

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

theorem QEC.Coding.BDL26RXFaceEdgeTower.second_search (S : OddScale) (n : Nat) (u : XSyndromeDomain S n)
    (q : Physical S (n+2)) (t : Tower S n q) (hs : firstReadout S n u=0) :
    BDL26LevelTwoLocalBranchEndpoint.localSuccess S (secondReadout S n u q) := by sorry
