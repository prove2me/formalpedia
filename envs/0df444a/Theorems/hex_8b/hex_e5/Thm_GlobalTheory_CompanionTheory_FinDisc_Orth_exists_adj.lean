-- Prove2me | Theorems.hex_8b.hex_e5.Thm_GlobalTheory_CompanionTheory_FinDisc_Orth_exists_adj
-- name    : GlobalTheory.CompanionTheory.FinDisc.Orth.exists_adj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:43:15.395779+00:00
-- url     : https://prove2.me/theorems/8be5d20c-35f9-5e35-aab4-02d8e140dc69
-- title:
--   Orth: exists adj
-- statement:
--   The Orth construction uses the exists adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrthogonalOfNonIsomorphic.lean#L92-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrthogonalOfNonIsomorphic.lean#L92-L120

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
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_78.hex_31.Thm_GlobalTheory_PosTrace_exists_adj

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

theorem GlobalTheory.CompanionTheory.FinDisc.Orth.exists_adj (μ : Measure (GA E N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (o : Op E N) :
    ∃ o' : Op E N, ∀ {V W : Submodule ℂ (Sm E N)}, IsDiscrete V → IsDiscrete W → ∀ x ∈ V, ∀ y ∈ W,
      ⟪l2Map μ x, l2Map μ (act o y)⟫_ℂ = ⟪l2Map μ (act o' x), l2Map μ y⟫_ℂ := by sorry
