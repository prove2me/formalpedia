-- Prove2me | Theorems.hex_b6.hex_f8.Thm_GlobalTheory_SqTop_thbSt_of_inputs
-- name    : GlobalTheory.SqTop.thbSt_of_inputs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:02:24.959318+00:00
-- url     : https://prove2.me/theorems/b6f8f898-a8af-5497-86f0-98692eadb056
-- title:
--   Sq Top: thb St of inputs
-- statement:
--   The Sq Top construction uses the thb St of inputs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToricValueHeightBoundOfDenominatorsMeans.lean#L158-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToricValueHeightBoundOfDenominatorsMeans.lean#L158-L241

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_53.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_VpBounds
import Definitions.hex_2f.hex_98.Def_Formalism_PairingDivisors_PairingDivisorProofs_Height
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_f6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_RootsOfUnityDivisibility
import Definitions.hex_24.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulPowIntegral
import Definitions.hex_f0.hex_73.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthTie
import Definitions.hex_8c.hex_29.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionLemmaFirst
import Definitions.hex_b1.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsNormMinpolyCoeffZeroPowNumberFieldStatement
import Definitions.hex_63.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanInfLogNormEmbeddingEqLogNormDivStatement
import Definitions.hex_78.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationMinpolyCoeffZeroGeOfPowMulIntegralStatement
import Definitions.hex_1d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanValuationNormOverDegreeSmulEqAddValuationStatement
import Definitions.hex_0d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricValueHeightBoundOfDenominatorsMeans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Polynomial IsDedekindDomain
open Formalism.DivisionValues (vw lw)
open GlobalTheory.FunObj.SqNum (IsMinPol meanVal_vw)
open GlobalTheory GlobalTheory.SqTop
open GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.ChiGrid

theorem GlobalTheory.SqTop.thbSt_of_inputs : GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds.ToricDenominator → FieldDat → TorEx → DenEx → DenSum → BetaArch → ThbSt := by sorry
