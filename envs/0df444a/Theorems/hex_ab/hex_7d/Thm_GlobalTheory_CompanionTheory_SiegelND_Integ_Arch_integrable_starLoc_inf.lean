-- Prove2me | Theorems.hex_ab.hex_7d.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Arch_integrable_starLoc_inf
-- name    : GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.integrable_starLoc_inf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:48:43.645198+00:00
-- url     : https://prove2.me/theorems/ab7d6383-0eb6-5005-8bbd-7263b5044d22
-- title:
--   Arch: integrable star Loc inf
-- statement:
--   The Arch construction uses the integrable star Loc inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanSiegelWeilIntegralIdentity.lean#L42-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanSiegelWeilIntegralIdentity.lean#L42-L92

import Mathlib
import Definitions.hex_fa.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaPartD
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_d6.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermInf
import Definitions.hex_70.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableHermC
import Definitions.hex_42.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatC
import Definitions.hex_5e.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdeleHaarMapEqScaledVolumeStatement
import Definitions.hex_8c.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicCharacterArchimedeanFormStatement
import Definitions.hex_1e.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanOrbitalIntegralHuaBoundStatement
import Definitions.hex_a0.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanOrbitalIntegralContinuousStatement
import Definitions.hex_d6.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductHuaDeterminantIntegrableStatement
import Definitions.hex_b5.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComplexCoordinatesExistAtInfinityStatement
import Definitions.hex_ec.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanCharacterInCoordinatesStatement
import Definitions.hex_26.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianArchimedeanComplexCoordinatesStatement
import Definitions.hex_b6.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TupleArchimedeanComplexCoordinatesStatement
import Definitions.hex_49.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanSiegelWeilIntegralIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CompanionTheory.SiegelND.Integ
open GlobalTheory.CompanionTheory.SiegelND.Integ.Arch NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Arch

theorem GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.integrable_starLoc_inf : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
  IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J →
  ∀ n : ℕ, 2 * n < M → ∀ ψ : AddChar (AF F) ℂ, IsCharAF F ψ →
  ∀ μ : Measure (Fin n → Fin M → Ainf F ⊗[F] E), μ.IsAddHaarMeasure →
  ∀ ν : Measure (HermR (Ainf F) σ n), ν.IsAddHaarMeasure →
  ∀ P : (Fin n → Fin M → Ainf F ⊗[F] E) → ℂ, GlobalTheory.Published.SiegelOneVector.IsSchwartzArch P →
    Integrable (starLoc (Ainf F) σ J (psiInf F ψ) μ P) ν := by sorry
