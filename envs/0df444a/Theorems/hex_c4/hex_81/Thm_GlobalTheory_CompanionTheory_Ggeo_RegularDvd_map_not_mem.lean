-- Prove2me | Theorems.hex_c4.hex_81.Thm_GlobalTheory_CompanionTheory_Ggeo_RegularDvd_map_not_mem
-- name    : GlobalTheory.CompanionTheory.Ggeo.RegularDvd.map_not_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:56:48.050875+00:00
-- url     : https://prove2.me/theorems/c48144f9-cab9-4a23-b971-5b1e1e705bb6
-- title:
--   Regular Dvd: map not mem
-- statement:
--   The Regular Dvd construction uses the map not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrimeIdealExtensionLocalDomain.lean#L106-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrimeIdealExtensionLocalDomain.lean#L106-L112

import Mathlib
import Definitions.hex_7b.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeIdealExtensionLocalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo GlobalTheory.CompanionTheory.Ggeo.RegularDvd

theorem GlobalTheory.CompanionTheory.Ggeo.RegularDvd.map_not_mem {R B : Type} [CommRing R] [CommRing B] (u : R →+* B) (p : Ideal R)
    (hp : p.IsMaximal) (m : Ideal B) (hm : m.IsMaximal) (hpm : p.map u ≤ m) (t : R) (ht : t ∉ p) :
    u t ∉ m := by sorry
