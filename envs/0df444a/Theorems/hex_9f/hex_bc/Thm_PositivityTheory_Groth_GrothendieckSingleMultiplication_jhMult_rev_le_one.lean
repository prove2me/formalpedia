-- Prove2me | Theorems.hex_9f.hex_bc.Thm_PositivityTheory_Groth_GrothendieckSingleMultiplication_jhMult_rev_le_one
-- name    : PositivityTheory.Groth.GrothendieckSingleMultiplication.jhMult_rev_le_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:31:12.181659+00:00
-- url     : https://prove2.me/theorems/9fbcbe00-231e-5af5-b823-51db7f94a68b
-- title:
--   Grothendieck Single Multiplication: jh Mult rev le one
-- statement:
--   The Grothendieck Single Multiplication construction uses the jh Mult rev le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/MultOne.lean#L130-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/MultOne.lean#L130-L144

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

theorem PositivityTheory.Groth.GrothendieckSingleMultiplication.jhMult_rev_le_one (c : Cls k) (_𝔪 : Multiset (Segment k)) {h : ℕ} (x : Fin h → IrrGL k) (y : IrrGL k)
    (Δ : Fin h → Segment k) (hΔo : ∀ i j, i < j → ¬ (Δ i).Precedes (Δ j)) (hΔL : ∀ i, IsLSeg (Δ i) (x i).rep)
    (hdr : ∑ a, (x (Fin.rev a)).1 = y.1) (hsoc : IsSocle (IrrGL.rep y) (prodIrr (x ∘ Fin.rev) hdr)) :
    jhMult (IrrGL.rep y) (prodIrr (x ∘ Fin.rev) hdr) ≤ 1 := by sorry
