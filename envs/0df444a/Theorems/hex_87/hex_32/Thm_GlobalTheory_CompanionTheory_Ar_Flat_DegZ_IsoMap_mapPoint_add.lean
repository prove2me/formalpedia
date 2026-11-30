-- Prove2me | Theorems.hex_87.hex_32.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_IsoMap_mapPoint_add
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.DegZ.IsoMap.mapPoint_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:21:40.661529+00:00
-- url     : https://prove2.me/theorems/8732e252-d46e-5815-8537-84c43a5c8133
-- title:
--   Iso Map: map Point add
-- statement:
--   The Iso Map construction uses the map Point add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IntersectionHiddenFirst.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IntersectionHiddenFirst.lean#L60-L64

import Mathlib
import Definitions.hex_38.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSubMemEigW
import Definitions.hex_f8.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_BiextChangeSecondFactor
import Definitions.hex_09.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionHiddenFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.DegZ
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegZ GlobalTheory.CompanionTheory.Ar.Flat.DegZ.IsoMap
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.LogPf ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O]
variable {f} {B : Germ.FB R d O} {C : Germ.FB S d O}

theorem GlobalTheory.CompanionTheory.Ar.Flat.DegZ.IsoMap.mapPoint_add (h : IsMapOf f B C) {n : ℕ} {a b : Pt R n d} (ha : Zp a) (hb : Zp b) :
    mP f (B.G.add a b) = C.G.add (mP f a) (mP f b) := by sorry
