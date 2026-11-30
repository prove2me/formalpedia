-- Prove2me | Theorems.hex_6c.hex_e2.Thm_P2M_GlobalTheory_CompletedInvariants_map_dvd__2e4d06006918
-- name    : P2M_GlobalTheory_CompletedInvariants_map_dvd__2e4d06006918
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:26:28.917484+00:00
-- url     : https://prove2.me/theorems/6ce23601-8bc3-4d62-b595-6cf90e7d0790
-- title:
--   P2 M Global Theory Completed Invariants map dvd  2e4d06006918: P2 M Global Theory Completed Invariants map dvd  2e4d06006918
-- statement:
--   The P2 M Global Theory Completed Invariants map dvd  2e4d06006918 construction uses the P2 M Global Theory Completed Invariants map dvd  2e4d06006918 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompletedLocalisationInvariants.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompletedLocalisationInvariants.lean#L24-L27

import Mathlib
import Definitions.hex_c5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletedLocalisationInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
open GlobalTheory
open GlobalTheory.CompletedInvariants

theorem P2M_GlobalTheory_CompletedInvariants_map_dvd__2e4d06006918 {O R S : Type} [CommRing O] [CommRing R] [CommRing S] [Algebra O R] [Algebra O S]
    (f : R →ₐ[O] S) (p k : ℕ) {z : R} (h : (p : R) ^ k ∣ z) : (p : S) ^ k ∣ f z := by sorry

alias «GlobalTheory».«CompletedInvariants».«map_dvd'» := P2M_GlobalTheory_CompletedInvariants_map_dvd__2e4d06006918
