-- Prove2me | Theorems.hex_d7.hex_ea.Thm_GlobalTheory_CompanionTheory_FinDiscRepr_end_coeff_continuous
-- name    : GlobalTheory.CompanionTheory.FinDiscRepr.end_coeff_continuous
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-11T06:27:00.576492+00:00
-- url     : https://prove2.me/theorems/d7eae00b-3267-5ef2-8928-04224a7464ec
-- title:
--   Fin Disc Repr: end coeff continuous
-- statement:
--   The Fin Disc Repr construction uses the end coeff continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RepresentationUnitaryAverage.lean#L118-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RepresentationUnitaryAverage.lean#L118-L144

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_b0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIntegrableSmoothSubmoduleGL
import Definitions.hex_86.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleDiscreteSpaces
import Definitions.hex_f3.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepresentationUnitaryAverage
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

theorem GlobalTheory.CompanionTheory.FinDiscRepr.end_coeff_continuous {M : Type} [AddCommGroup M] [Module ℂ M]
    (A : Submodule ℂ M) [FiniteDimensional ℂ A] (r : K → A →ₗ[ℂ] A)
    (hr : ∀ ℓ : M →ₗ[ℂ] ℂ, ∀ a : A, Continuous fun k => ℓ (r k a : M))
    (η : (A →ₗ[ℂ] A) →ₗ[ℂ] ℂ) : Continuous fun k => η (r k) := by sorry
