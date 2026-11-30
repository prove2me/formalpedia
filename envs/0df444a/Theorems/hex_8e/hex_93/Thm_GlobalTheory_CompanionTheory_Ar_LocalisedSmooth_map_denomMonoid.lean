-- Prove2me | Theorems.hex_8e.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LocalisedSmooth_map_denomMonoid
-- name    : GlobalTheory.CompanionTheory.Ar.LocalisedSmooth.map_denomMonoid
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:08:20.258856+00:00
-- url     : https://prove2.me/theorems/8e932226-0e38-419d-a507-aa9cc5cb1b37
-- title:
--   Localised Smooth: map denom Monoid
-- statement:
--   The Localised Smooth construction uses the map denom Monoid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SmoothMapLocalizationCompat.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SmoothMapLocalizationCompat.lean#L12-L19

import Mathlib
import Definitions.hex_73.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothMapLocalizationCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocalisedSmooth

theorem GlobalTheory.CompanionTheory.Ar.LocalisedSmooth.map_denomMonoid {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (c : R) :
    (denomMonoid c).map f = denomMonoid (f c) := by sorry
