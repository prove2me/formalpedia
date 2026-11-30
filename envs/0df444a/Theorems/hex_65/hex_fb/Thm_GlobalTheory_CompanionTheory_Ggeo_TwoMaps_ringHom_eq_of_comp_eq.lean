-- Prove2me | Theorems.hex_65.hex_fb.Thm_GlobalTheory_CompanionTheory_Ggeo_TwoMaps_ringHom_eq_of_comp_eq
-- name    : GlobalTheory.CompanionTheory.Ggeo.TwoMaps.ringHom_eq_of_comp_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:19:12.885685+00:00
-- url     : https://prove2.me/theorems/65fbce5d-3c47-4325-8c9c-512aeec6a902
-- title:
--   Two Maps: ring Hom eq of comp eq
-- statement:
--   The Two Maps construction uses the ring Hom eq of comp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NumberFieldMapsLocalRingUnique.lean#L7-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NumberFieldMapsLocalRingUnique.lean#L7-L55

import Mathlib
import Definitions.hex_6f.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NumberFieldMapsLocalRingUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo GlobalTheory.CompanionTheory.Ggeo.TwoMaps
open Polynomial

theorem GlobalTheory.CompanionTheory.Ggeo.TwoMaps.ringHom_eq_of_comp_eq (K : Type) [Field K] [NumberField K] (B : Type) [CommRing B]
    [IsLocalRing B] (Ω : Type) [Field Ω] (π : B →+* Ω) (s t : K →+* B)
    (h : π.comp s = π.comp t) : s = t := by sorry
