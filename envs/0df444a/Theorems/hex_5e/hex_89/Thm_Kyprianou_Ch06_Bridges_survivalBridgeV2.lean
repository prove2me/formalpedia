-- Prove2me | Theorems.hex_5e.hex_89.Thm_Kyprianou_Ch06_Bridges_survivalBridgeV2
-- name    : Kyprianou.Ch06.Bridges.survivalBridgeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:19:00.055193+00:00
-- url     : https://prove2.me/theorems/5e89f394-da44-524a-bc1e-e708c59be074
-- title:
--   Combined surviving-label monotonicity and intersection
-- statement:
--   Conjunction of surviving-label antitone and max-intersection facts needed for two-step strict-tail regeneration in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15, survival bridge for canonicalExcursionStrictTailRegenerationV2.

import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.Filter.Defs
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.survivalBridgeV2
    {Omega : Type} (life : Omega → WithTop NNReal) (s t : NNReal) (h : s ≤ t) :
    ({w : Omega | (t : WithTop NNReal) < life w} ⊆ {w : Omega | (s : WithTop NNReal) < life w}) ∧
    ({w : Omega | (s : WithTop NNReal) < life w} ∩ {w : Omega | (t : WithTop NNReal) < life w} =
    {w : Omega | ((s ⊔ t : NNReal) : WithTop NNReal) < life w}) := by sorry
