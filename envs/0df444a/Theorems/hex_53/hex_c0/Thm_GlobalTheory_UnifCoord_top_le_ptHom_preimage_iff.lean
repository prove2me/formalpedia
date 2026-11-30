-- Prove2me | Theorems.hex_53.hex_c0.Thm_GlobalTheory_UnifCoord_top_le_ptHom_preimage_iff
-- name    : GlobalTheory.UnifCoord.top_le_ptHom_preimage_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:20:11.853349+00:00
-- url     : https://prove2.me/theorems/53c0bf95-d223-41a0-b902-cf46ddfeb663
-- title:
--   Unif Coord: top le pt Hom preimage iff
-- statement:
--   The Unif Coord construction uses the top le pt Hom preimage iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsWeierstrassCoordinatesOnLine.lean#L101-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsWeierstrassCoordinatesOnLine.lean#L101-L110

import Mathlib
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_71.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsIsoAppLEOfOpensRange
import Definitions.hex_5c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsEqPtHomOfIsLocalRing
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_b4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsWeierstrassCoordinatesOnLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.WeierstrassCurve
open scoped CategoryTheory.Obj UpperHalfPlane
open GlobalTheory GlobalTheory.UnifCoord
open Filter Topology

theorem GlobalTheory.UnifCoord.top_le_ptHom_preimage_iff {R : Type} [CommRing R] (W : WeierstrassCurve R) (f : R →+* ℂ)
    (P : Fin 3 → ℂ) (hP : IsUnimodularSol (W.map f) P) (i : Fin 3) :
    ⊤ ≤ ptHom W f P hP ⁻¹ᵁ coordOpen W i ↔ P i ≠ 0 := by sorry
