-- Prove2me | Theorems.hex_54.hex_48.Thm_GlobalTheory_HeightMeanValueBounds_htLe_of_real
-- name    : GlobalTheory.HeightMeanValueBounds.htLe_of_real
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:40:43.480028+00:00
-- url     : https://prove2.me/theorems/5448df0b-c4ac-5d44-a252-049bc679bf6e
-- title:
--   Height Mean Value Bounds: ht Le of real
-- statement:
--   The Height Mean Value Bounds construction uses the ht Le of real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToricValueHeightBoundOfDenominatorsMeans.lean#L127-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToricValueHeightBoundOfDenominatorsMeans.lean#L127-L151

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
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2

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
open GlobalTheory GlobalTheory.HeightMeanValueBounds
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.HeightMeanValueBounds.htLe_of_real [StarRing K] (g : Formalism.PairingDivisionLocalBalance.Pl K → ℤ) (y y' : Formalism.PairingDivisionLocalBalance.Pl K → ℝ) (z : K) (H : ℝ)
    (hg : ∀ w, g w = GlobalTheory.LeafRestExamples.truncZero (y w)) (hy' : ∀ w, y' w = vw w z + y w)
    (h1 : (Function.support fun w => lw w * |y w|).Finite) (h2 : (Function.support fun w => lw w * |y' w|).Finite)
    (s1 : ∑ᶠ w, lw w * |y w| ≤ H) (s2 : ∑ᶠ w, lw w * |y' w| ≤ H) :
    Formalism.PairingDivisionLocalBalance.HtLe g z (2 * H) := by sorry
