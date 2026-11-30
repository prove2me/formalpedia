-- Prove2me | Theorems.hex_66.hex_30.Thm_QEC_Coding_BDL26RXFaceEdgeTower_original_correction_equation
-- name    : QEC.Coding.BDL26RXFaceEdgeTower.original_correction_equation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T10:07:43.863015+00:00
-- url     : https://prove2.me/theorems/66304648-9d0b-42e4-a89b-2544d6ce3b6e
-- title:
--   BDL26 RXFace Edge Tower: original correction equation
-- statement:
--   The BDL26 RXFace Edge Tower construction uses the original correction equation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/RXFaceEdgeTower.lean#L547-L553
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/RXFaceEdgeTower.lean#L547-L553

import Definitions.hex_3f.hex_68.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_FirstZeroQVertexTower
import Definitions.hex_74.hex_e6.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_BoundaryTailInvariance
import Definitions.hex_f1.hex_40.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_RXFaceEdgeTower
import Theorems.hex_3b.hex_e8.Thm_QEC_Coding_BDL26FirstZeroEmptySuffix_original_correction_equation
import Theorems.hex_5f.hex_fc.Thm_QEC_Coding_BDL26FirstZeroFaceEndpoint_original_correction_equation
import Theorems.hex_c6.hex_aa.Thm_QEC_Coding_BDL26FirstZeroQVertexTower_original_correction_equation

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

theorem QEC.Coding.BDL26RXFaceEdgeTower.original_correction_equation (S : OddScale) (n : Nat) (u : XSyndromeDomain S n)
    (q : Physical S (n+2)) (t : Tower S n q) (hs : firstReadout S n u=0) :
    (SuffixData S n).family.coboundary0 (TopIndex n) (fullPotential S n u q t)=
      flip S n q+xCorrection S n u+xCorrection S n (translateX S n u (flip S n q)) := by sorry
