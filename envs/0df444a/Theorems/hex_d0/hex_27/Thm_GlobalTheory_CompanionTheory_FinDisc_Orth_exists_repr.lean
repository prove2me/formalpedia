-- Prove2me | Theorems.hex_d0.hex_27.Thm_GlobalTheory_CompanionTheory_FinDisc_Orth_exists_repr
-- name    : GlobalTheory.CompanionTheory.FinDisc.Orth.exists_repr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:42:58.809039+00:00
-- url     : https://prove2.me/theorems/d027746b-6299-5349-86d6-0f8e9d5d4a6f
-- title:
--   Orth: exists repr
-- statement:
--   The Orth construction uses the exists repr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrthogonalOfNonIsomorphic.lean#L60-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrthogonalOfNonIsomorphic.lean#L60-L90

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_b0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIntegrableSmoothSubmoduleGL
import Definitions.hex_86.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleDiscreteSpaces
import Definitions.hex_db.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarRightInvariantStatement
import Definitions.hex_3a.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralEqL2InnerStatement
import Definitions.hex_0f.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightTranslateIsometryStatement
import Definitions.hex_46.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieSkewAdjointBisStatement
import Definitions.hex_b7.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepresentationUnitaryAverageStatement
import Definitions.hex_d9.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvariantProjectionStatement
import Definitions.hex_d7.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteDimCompactStableStatement
import Definitions.hex_78.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenCompactSubgroupLeStatement
import Definitions.hex_e3.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalOfNonIsomorphic
import Theorems.hex_a9.hex_06.Thm_GlobalTheory_WittLow_exists_repr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical InnerProductSpace ComplexConjugate
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.AutomorphicL2Unitary GlobalTheory.SqIntGL
open scoped GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinDisc GlobalTheory.CompanionTheory.FinDisc.Orth
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

theorem GlobalTheory.CompanionTheory.FinDisc.Orth.exists_repr (μ : Measure (GA E N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {V V' : Submodule ℂ (Sm E N)}
    (hV : IsDiscrete V) (hV' : IsDiscrete V') {x : Sm E N} (hx : x ∈ V) :
    ∃ y ∈ V', ∀ z ∈ V', ⟪l2Map μ z, l2Map μ x⟫_ℂ = ⟪l2Map μ z, l2Map μ y⟫_ℂ := by sorry
