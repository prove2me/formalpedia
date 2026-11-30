-- Prove2me | Theorems.hex_cb.hex_d7.Thm_GlobalTheory_adjoinRoot_map_mk_map
-- name    : GlobalTheory.adjoinRoot_map_mk_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:58:00.326751+00:00
-- url     : https://prove2.me/theorems/cbd7b88a-d5aa-40c5-92d6-72073010210f
-- title:
--   Global Theory: adjoin Root map mk map
-- statement:
--   The Global Theory construction uses the adjoin Root map mk map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceAdjoinRootMap.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceAdjoinRootMap.lean#L6-L11

import Mathlib
import Definitions.hex_cf.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceAdjoinRootMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory

theorem GlobalTheory.adjoinRoot_map_mk_map {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (h f : R[X]) :
    AdjoinRoot.map g h (h.map g) dvd_rfl (AdjoinRoot.mk h f) = AdjoinRoot.mk (h.map g) (f.map g) := by sorry
