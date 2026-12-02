-- Prove2me | Theorems.hex_be.hex_40.Thm_SheetDecomposition_Univ_tz_support
-- name    : SheetDecomposition.Univ.tz_support
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T17:34:09.250579+00:00
-- url     : https://prove2.me/theorems/be402020-bbb7-5b89-8f9c-1b7b1d545dc3
-- title:
--   Univ: tz support
-- statement:
--   The Univ construction uses the tz support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BaseUnifUnivC.lean#L56-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BaseUnifUnivC.lean#L56-L101

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_f9.hex_e6.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifRiem
import Definitions.hex_48.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BigZe
import Definitions.hex_13.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelTransformSymplecticImaginaryStatement
import Definitions.hex_35.hex_00.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelNormalFormOfHermitianStatement
import Definitions.hex_d0.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallDomainIffPosDefStatement
import Definitions.hex_44.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetEqBallPotentialStatement
import Definitions.hex_4e.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SymmetricMatrixInBallImageStatement
import Definitions.hex_07.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConjugateEmbeddingsCriterionStatement
import Definitions.hex_08.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelTransformCommutesActionStatement
import Definitions.hex_9c.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SpanStandardBasisEigenspaceStatement
import Definitions.hex_b7.hex_89.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifUnivA
import Definitions.hex_a1.hex_f9.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifUnivB
import Definitions.hex_89.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsNormalizedRiemannLatticeStatement
import Definitions.hex_41.hex_50.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifUnivC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.Cusp.Univ
noncomputable section
open SheetDecomposition SheetDecomposition.Univ
variable {I : Type} [Fintype I]

theorem SheetDecomposition.Univ.tz_support [DecidableEq I] (Z : Matrix I I ℂ) (d : I → ℂ) (M : (I → ℂ) →ₗ[ℂ] (I → ℂ))
    (h : ∀ z, tz Z (d * z) = M (tz Z z)) (i k : I) : d i * Z i k = Z i k * star (d k) := by sorry
