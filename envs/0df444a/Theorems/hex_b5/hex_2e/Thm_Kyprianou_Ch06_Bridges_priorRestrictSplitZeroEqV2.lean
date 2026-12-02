-- Prove2me | Theorems.hex_b5.hex_2e.Thm_Kyprianou_Ch06_Bridges_priorRestrictSplitZeroEqV2
-- name    : Kyprianou.Ch06.Bridges.priorRestrictSplitZeroEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:03:00.800868+00:00
-- url     : https://prove2.me/theorems/b52e7a04-a9aa-5e41-9a29-fd003eecb39b
-- title:
--   Prior mass of a preimage sees only the zero part
-- statement:
--   The prior mass of a shift preimage equals the mass of the preimage of its zero part: on the prior set every shifted label is zero, so intersecting with the zero fiber changes nothing under the prior restriction.
-- source:
--   Kyprianou (2006), Theorem 6.15; strict-tail regeneration part 1 plan 793778fa. Zero-part identification for prior preimages.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorRestrictSplitZeroEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (T : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet T → ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T) = (mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' (T ∩ {b : NNReal × ExcursionMarkV2 | b.1 = 0}))) := by sorry
