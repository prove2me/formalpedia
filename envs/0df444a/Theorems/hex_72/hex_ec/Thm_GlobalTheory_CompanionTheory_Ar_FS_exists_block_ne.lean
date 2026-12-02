-- Prove2me | Theorems.hex_72.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_FS_exists_block_ne
-- name    : GlobalTheory.CompanionTheory.Ar.FS.exists_block_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:09:09.062806+00:00
-- url     : https://prove2.me/theorems/72ecb3be-f78b-5b49-9697-a6c64f22e43f
-- title:
--   FS: exists block ne
-- statement:
--   The FS construction uses the exists block ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsPositiveHermitianLine.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsPositiveHermitianLine.lean#L33-L40

import Mathlib
import Definitions.hex_28.hex_ca.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPeriodAtRestrict
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_75.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PFsLineLevi
import Definitions.hex_04.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PFsLineSmooth
import Definitions.hex_dc.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_FubiniLeviGen
import Definitions.hex_a6.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSmallGenHeightsNonneg
import Definitions.hex_91.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogXpow
import Definitions.hex_ee.hex_25.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPositiveHermitianLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FS
open MvPolynomial Filter Topology
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.FubiniStudyLeviForm
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]

theorem GlobalTheory.CompanionTheory.Ar.FS.exists_block_ne {z w : (Σ k, J k) → ℂ} (hw : ∀ c : K → ℂ, w ≠ torusSmul c z) :
    ∃ k, ∀ c : ℂ, (fun i => w ⟨k, i⟩) ≠ fun i => c * z ⟨k, i⟩ := by sorry
