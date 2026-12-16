-- Prove2me | Theorems.hex_be.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_Fan_exists_rcone_cover_contact
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.exists_rcone_cover_contact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:21:14.682742+00:00
-- url     : https://prove2.me/theorems/be002f75-0067-5712-9238-90c446e3383f
-- title:
--   Fan: exists rcone cover contact
-- statement:
--   The Fan construction uses the exists rcone cover contact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsPsdFormsCoverContactSet.lean#L64-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsPsdFormsCoverContactSet.lean#L64-L87

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_dc.hex_85.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_IntEqZeroOfForallTwoPowDvd
import Definitions.hex_1d.hex_cc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsFiniteBelowModTwo
import Definitions.hex_e8.hex_d9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsPsdFormsCoverContactSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan
variable {O : Type} [CommRing O] {X : Type} [AddCommGroup X] [Module O X]

theorem GlobalTheory.CompanionTheory.Ar.Fan.exists_rcone_cover_contact : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O)
    (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X] (ι : Type) [Finite ι] (a : ι → X),
    HasRedCover bar X → Covers2 a → ∃ (k : ℕ) (m : Fin k → ℕ) (u : ∀ j, Fin (m j) → LinearMap.BilinForm ℤ X),
      (∀ j i y z, u j i y z = u j i z y) ∧ (∀ j i y, 0 ≤ u j i y y) ∧
      ∀ B ∈ contact bar a, IsPosDef B → ∃ j, B ∈ rcone (u j) := by sorry
