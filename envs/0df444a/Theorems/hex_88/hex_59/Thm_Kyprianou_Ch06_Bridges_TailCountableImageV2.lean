-- Prove2me | Theorems.hex_88.hex_59.Thm_Kyprianou_Ch06_Bridges_TailCountableImageV2
-- name    : Kyprianou.Ch06.Bridges.TailCountableImageV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T16:40:44.742683+00:00
-- url     : https://prove2.me/theorems/8859d014-430f-5e8c-9c95-496f29e3a485
-- title:
--   Tail shift preserves countability with restoration
-- statement:
--   The tail shift sends countable label sets to countable sets, empty to empty, singletons to singletons, and restores labels on the prior-tail overlap region.
-- source:
--   Strict-tail helper for e7998f18: countable simple preterminal config must stay countable after tail shift. Uses Set.Countable.image, image_empty, image_singleton, plus tsub_add_cancel_of_le for restoration.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
set_option autoImplicit false
open Set MeasureTheory

theorem Kyprianou.Ch06.Bridges.TailCountableImageV2 (E : Type) [MeasurableSpace E] (s : NNReal) : (∀ A : Set (NNReal × E), A.Countable → ((fun a : NNReal × E => (a.1 - s, a.2)) '' A).Countable) ∧ ((fun a : NNReal × E => (a.1 - s, a.2)) '' (∅ : Set (NNReal × E)) = ∅) ∧ (∀ a : NNReal × E, (fun b : NNReal × E => (b.1 - s, b.2)) '' {a} = {(a.1 - s, a.2)}) ∧ (∀ a : NNReal × E, s ≤ a.1 → ((a.1 - s, a.2) : NNReal × E).1 + s = a.1) := by sorry
