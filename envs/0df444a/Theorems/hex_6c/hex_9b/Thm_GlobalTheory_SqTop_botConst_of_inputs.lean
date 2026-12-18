-- Prove2me | Theorems.hex_6c.hex_9b.Thm_GlobalTheory_SqTop_botConst_of_inputs
-- name    : GlobalTheory.SqTop.botConst_of_inputs
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T04:47:51.147454+00:00
-- url     : https://prove2.me/theorems/6c9bd0d9-d62d-5d91-970b-6371cddfaaf1
-- title:
--   Sq Top: bot Const of inputs
-- statement:
--   The Sq Top construction uses the bot Const of inputs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottomConstantOfTheta.lean#L61-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottomConstantOfTheta.lean#L61-L100

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_c8.hex_a1.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_AuxiliaryPrimeNeTypePrime
import Definitions.hex_58.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleConstantAtStatement
import Definitions.hex_8c.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleConstantNormalizedStatement
import Definitions.hex_75.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationProportionalityRatioLeBottomPairsStatement
import Definitions.hex_d5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsExtraRest
import Definitions.hex_2d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomConstantOfTheta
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open Formalism.DivisionValues (vw)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.NormSum (Pair Tup)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SqTop
open BotConstPf

theorem GlobalTheory.SqTop.botConst_of_inputs : GlobalTheory.FunPr.Hypotheses₂ → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.ThetaIntegralsAgree → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.LocalMatching →
    (∀ D, GlobalTheory.NormSum.Inp D) → BotSmall → LNe → BotConst := by sorry
