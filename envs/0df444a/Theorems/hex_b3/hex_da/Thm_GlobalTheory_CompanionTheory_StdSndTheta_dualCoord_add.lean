-- Prove2me | Theorems.hex_b3.hex_da.Thm_GlobalTheory_CompanionTheory_StdSndTheta_dualCoord_add
-- name    : GlobalTheory.CompanionTheory.StdSndTheta.dualCoord_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:55:17.243537+00:00
-- url     : https://prove2.me/theorems/b3da9157-ff66-5247-b5b0-fadee9c3c853
-- title:
--   Std Snd Theta: dual Coord add
-- statement:
--   The Std Snd Theta construction uses the dual Coord add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsThetaFunctionStandardPairSecond.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsThetaFunctionStandardPairSecond.lean#L30-L34

import Mathlib
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_16.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstStandardPairMemberHasThetaFunction
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapMulInv
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_7a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaFunctionStandardPairSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Grid GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle GlobalTheory.ConstRatio
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdSndTheta
variable {D : D7}
local notation "OO" => Formalism.L2.Herm.intAf D.host.F D.host.E

theorem GlobalTheory.CompanionTheory.StdSndTheta.dualCoord_add (A' WW : HSp D) (βA' : GL (Fin A'.rank) (EAf D)) (βW : GL (Fin WW.rank) (EAf D)) (x y : WO A' WW) :
    dualCoord A' WW βA' βW (x + y) = dualCoord A' WW βA' βW x + dualCoord A' WW βA' βW y := by sorry
