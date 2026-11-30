-- Prove2me | Theorems.hex_c3.hex_95.Thm_GlobalTheory_trace_adjoinRoot_map
-- name    : GlobalTheory.trace_adjoinRoot_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:43:06.488116+00:00
-- url     : https://prove2.me/theorems/c3950abe-b3e2-473a-bd99-035b12cf7b02
-- title:
--   Global Theory: trace adjoin Root map
-- statement:
--   The Global Theory construction uses the trace adjoin Root map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceAdjoinRootMap.lean#L13-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceAdjoinRootMap.lean#L13-L49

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

theorem GlobalTheory.trace_adjoinRoot_map : ∀ (R S : Type) [CommRing R] [CommRing S] (g : R →+* S) (h : R[X]),
    h.Monic → ∀ x : AdjoinRoot h, g (Algebra.trace R (AdjoinRoot h) x) =
      Algebra.trace S (AdjoinRoot (h.map g)) (AdjoinRoot.map g h (h.map g) dvd_rfl x) := by sorry
