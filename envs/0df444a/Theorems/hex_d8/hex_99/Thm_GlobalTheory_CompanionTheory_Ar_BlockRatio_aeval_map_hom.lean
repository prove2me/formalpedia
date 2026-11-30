-- Prove2me | Theorems.hex_d8.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_BlockRatio_aeval_map_hom
-- name    : GlobalTheory.CompanionTheory.Ar.BlockRatio.aeval_map_hom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:06:43.52403+00:00
-- url     : https://prove2.me/theorems/d899f327-75e8-5f73-bdbe-e1d29c0db406
-- title:
--   Block Ratio: aeval map hom
-- statement:
--   The Block Ratio construction uses the aeval map hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SmallPointsCoordRatioBound.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SmallPointsCoordRatioBound.lean#L28-L30

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_00.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmallPointsCoordRatioBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BlockRatio
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
variable {σ : Type} [Fintype σ]

theorem GlobalTheory.CompanionTheory.Ar.BlockRatio.aeval_map_hom {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (t : σ → A) (F : MvPolynomial σ ℤ) :
    MvPolynomial.aeval (fun j => f (t j)) F = f (MvPolynomial.aeval t F) := by sorry
