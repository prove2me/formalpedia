-- Prove2me | Theorems.hex_83.hex_fa.Thm_GlobalTheory_SqTop_betaArch_of_transport
-- name    : GlobalTheory.SqTop.betaArch_of_transport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:14:17.452176+00:00
-- url     : https://prove2.me/theorems/83fa1a78-5589-5881-8ed3-8fd703d894a7
-- title:
--   Sq Top: beta Arch of transport
-- statement:
--   The Sq Top construction uses the beta Arch of transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BetaConjugateMeanLogAbsBoundOfTransport.lean#L43-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BetaConjugateMeanLogAbsBoundOfTransport.lean#L43-L144

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_6a.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LatticeNormTransport
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_DedekindZetaEqSumRealEisenstein
import Definitions.hex_67.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricSumEqHeckeLValueMulAuxiliaryFactors
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_29.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanLogNormConjugatesOverIdealClassesStatement
import Definitions.hex_f5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjugateCmValueCharacterPermutedWeightStatement
import Definitions.hex_1f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealNormPowSixMulDiscriminantClassInvStatement
import Definitions.hex_87.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassMeanLogNormDiscChowlaSelbergStatement
import Definitions.hex_59.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsImagQuadraticSubfieldOfToricCMFieldDataStatement
import Definitions.hex_22.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCmConstantAddLogDerivativeLeSquareTopBoundStatement
import Definitions.hex_7d.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BetaConjugateMeanLogAbsBoundOfTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport GlobalTheory.SqTop GlobalTheory.FunObj.SqNum
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SqTop
open GlobalTheory.BetaArchPf

theorem GlobalTheory.SqTop.betaArch_of_transport : GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport.Transport → FieldDat → LBound → TorEx → BetaArch := by sorry
