-- Prove2me | Theorems.hex_a9.hex_9d.Thm_GlobalTheory_BotCosetValue_cpt_toEAf
-- name    : GlobalTheory.BotCosetValue.cpt_toEAf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-11T05:58:27.246807+00:00
-- url     : https://prove2.me/theorems/a99d007d-4c20-5a12-b13b-6413ad05e48e
-- title:
--   Bot Coset Value: cpt to EAf
-- statement:
--   The Bot Coset Value construction uses the cpt to EAf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardPairSecondUnitBlockCosetRootOfUnity.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardPairSecondUnitBlockCosetRootOfUnity.lean#L33-L40

import Mathlib
import Definitions.hex_b5.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIdemEmpty
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeDoubleCosetClassesStabilisers
import Definitions.hex_7a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaFunctionStandardPairSecond
import Definitions.hex_50.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleLevelFixesVector
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_10.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatLConjIIffHform
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_bb.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairSecondUnitBlockCosetRootOfUnity
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open Formalism.DivisionValues (vw)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.NormSum (Pair Tup)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.BotSmallDict GlobalTheory.NormExact
open scoped Pointwise
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.BotCosetValue
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle Formalism.L2.DIV GlobalTheory.StdFrames
variable {D : D7}
local notation "OO" => Formalism.L2.Herm.intAf D.host.F D.host.E

theorem GlobalTheory.BotCosetValue.cpt_toEAf (Q : Pl D.host.E) (z : Formalism.L2.Theta.AE D) :
    cpt Q (toEAf D z) = GlobalTheory.LFun.finAdEquiv D.host.F D.host.E (finPart D z) Q := by sorry
