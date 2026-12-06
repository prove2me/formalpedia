-- Prove2me | Theorems.hex_6b.hex_54.Thm_PositivityTheory_Groth_GrothendieckSingleMultiplication_jhMult_le_one_of_equiv
-- name    : PositivityTheory.Groth.GrothendieckSingleMultiplication.jhMult_le_one_of_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:32:21.818977+00:00
-- url     : https://prove2.me/theorems/6b544b4a-69fc-5d7b-9b50-e53b12ac2999
-- title:
--   Grothendieck Single Multiplication: jh Mult le one of equiv
-- statement:
--   The Grothendieck Single Multiplication construction uses the jh Mult le one of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/MultOne.lean#L115-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/MultOne.lean#L115-L128

import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_32.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CanonicalSegmentsReverseOrderedStatement
import Definitions.hex_6d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCanonicalSegmentOrderStatement
import Definitions.hex_30.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReverseOrderedProductPermEquivStatement
import Definitions.hex_e6.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CanonicalProductEquivMultiplicityOneStatement
import Definitions.hex_5c.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPosStatement
import Definitions.hex_fb.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityOfEquivStatement
import Definitions.hex_33.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLengthStatement
import Definitions.hex_18.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JhMultMulLeOfSteps
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_c1.hex_bd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_MultOne
import Theorems.hex_5f.hex_f3.Thm_GlobalTheory_DefLift_AllPlus_jm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M Zc.Cos
set_option synthInstance.maxHeartbeats 400000
open PositivityTheory PositivityTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open PositivityTheory.Groth.GrothendieckSingleMultiplication

theorem PositivityTheory.Groth.GrothendieckSingleMultiplication.jhMult_le_one_of_equiv (y : IrrGL k) {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GL (Fin y.1) k) V} {g : ℕ} {z : Fin g → IrrGL k} {hz : ∑ b, (z b).1 = y.1}
    (hsoc : IsSocle (IrrGL.rep y) π) (e : π.Equiv (prodIrr z hz)) (hjm : jm z hz (prodIrr z hz) ≤ 1) :
    jhMult (IrrGL.rep y) π ≤ 1 := by sorry
