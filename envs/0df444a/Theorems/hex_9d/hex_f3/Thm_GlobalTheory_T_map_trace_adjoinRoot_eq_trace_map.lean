-- Prove2me | Theorems.hex_9d.hex_f3.Thm_GlobalTheory_T_map_trace_adjoinRoot_eq_trace_map
-- name    : GlobalTheory.T.map_trace_adjoinRoot_eq_trace_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:29:17.982861+00:00
-- url     : https://prove2.me/theorems/9df32447-e63f-47fe-834c-acf083dcce7e
-- title:
--   T: map trace adjoin Root eq trace map
-- statement:
--   The T construction uses the map trace adjoin Root eq trace map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceAdjoinRootMapStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceAdjoinRootMapStatement.lean#L6-L7

import Mathlib
import Definitions.hex_cf.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceAdjoinRootMap
import Mathlib
import Definitions.hex_2c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceAdjoinRootMapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.map_trace_adjoinRoot_eq_trace_map : ∀ (R S : Type) [CommRing R] [CommRing S] (g : R →+* S) (h : R[X]), h.Monic → ∀ x : AdjoinRoot h, g (Algebra.trace R (AdjoinRoot h) x) = Algebra.trace S (AdjoinRoot (h.map g)) (AdjoinRoot.map g h (h.map g) dvd_rfl x) := by sorry
