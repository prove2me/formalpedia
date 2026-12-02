-- Prove2me | Theorems.hex_93.hex_d4.Thm_Kyprianou_Ch06_Bridges_tailShiftPreimageComplEqV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftPreimageComplEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T21:11:47.08913+00:00
-- url     : https://prove2.me/theorems/93d4b151-e4ca-501b-8afb-33f13dafa88d
-- title:
--   Tail shift preimage preserves complements
-- statement:
--   The strict-tail shift preimage preserves complements. Supports preimage algebra for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: shift preimage complements.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailShiftPreimageComplEqV2
    (s : NNReal) (S : Set (NNReal × ExcursionMarkV2)) :
    ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' Sᶜ = (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' S)ᶜ)) := by sorry
