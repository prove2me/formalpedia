-- Prove2me | Theorems.hex_5b.hex_b5.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ProjectiveLinePlaces_valAt_push
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ProjectiveLinePlaces.valAt_push
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:46:42.237573+00:00
-- url     : https://prove2.me/theorems/5bb5ad15-88af-440c-8082-75ee5d87080f
-- title:
--   Projective Line Places: val At push
-- statement:
--   The Projective Line Places construction uses the val At push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ProjectiveLinePlaceTrivialOnConstants.lean#L67-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ProjectiveLinePlaceTrivialOnConstants.lean#L67-L74

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_ee.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsCoordsAtOfCoordTie
import Definitions.hex_b8.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ZarhinBundleKernelFirstCoordEquations
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
import Definitions.hex_3f.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ProjectiveLinePlaceTrivialOnConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ProjectiveLinePlaces
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]

theorem GlobalTheory.CompanionTheory.Ar.Flat.ProjectiveLinePlaces.valAt_push {Y : Scheme.{0}} {η : Spec (CommRingCat.of Ω) ⟶ Y} {z : Spec (CommRingCat.of R) ⟶ Y}
    (f : Y ⟶ X) [IsOpenImmersion f] {a : Ω} {r : R} (h : ValAt η z a r) : ValAt (η ≫ f) (z ≫ f) a r := by sorry
