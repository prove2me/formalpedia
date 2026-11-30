-- Prove2me | Theorems.hex_ab.hex_d2.Thm_GlobalTheory_CompanionTheory_Ar_Vert_map_aeval_int
-- name    : GlobalTheory.CompanionTheory.Ar.Vert.map_aeval_int
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:54:50.007137+00:00
-- url     : https://prove2.me/theorems/abd2de10-6c34-4a1f-ac11-376722801d00
-- title:
--   Vert: map aeval int
-- statement:
--   The Vert construction uses the map aeval int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsVerticalBound.lean#L73-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsVerticalBound.lean#L73-L78

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsVerticalBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Vert

theorem GlobalTheory.CompanionTheory.Ar.Vert.map_aeval_int {σ A B : Type*} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (π : A →+* B) (w : σ → A)
    (f : MvPolynomial σ ℤ) : π (aeval w f) = aeval (fun p => π (w p)) f := by sorry
