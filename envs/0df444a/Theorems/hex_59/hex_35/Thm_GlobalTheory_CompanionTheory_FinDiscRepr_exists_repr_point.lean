-- Prove2me | Theorems.hex_59.hex_35.Thm_GlobalTheory_CompanionTheory_FinDiscRepr_exists_repr_point
-- name    : GlobalTheory.CompanionTheory.FinDiscRepr.exists_repr_point
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-11T06:29:49.285398+00:00
-- url     : https://prove2.me/theorems/5935dd21-8e32-5d24-8e59-2a993ce2bd2a
-- title:
--   Fin Disc Repr: exists repr point
-- statement:
--   The Fin Disc Repr construction uses the exists repr point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RepresentationUnitaryAverage.lean#L55-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RepresentationUnitaryAverage.lean#L55-L109

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_b0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIntegrableSmoothSubmoduleGL
import Definitions.hex_86.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleDiscreteSpaces
import Definitions.hex_f3.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepresentationUnitaryAverage
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinDiscRepr
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

theorem GlobalTheory.CompanionTheory.FinDiscRepr.exists_repr_point (ν : Measure K) [ν.IsHaarMeasure]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (b : K → V)
    (hb : ∀ ℓ : V →ₗ[ℂ] ℂ, Continuous fun k => ℓ (b k)) :
    ∃ τ : V →ₗ[ℂ] ℂ, ∀ σ : V →ₗ[ℂ] ℂ,
      σ (b 1) = ∫ k, (starRingEnd ℂ) (τ (b k)) * σ (b k) ∂ν := by sorry
