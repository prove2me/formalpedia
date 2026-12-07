-- Prove2me | Theorems.hex_53.hex_ac.Thm_Kyprianou_Ch10_LampertiRepair_original_ordered_inverse_stopped_history_carries_reverse_observations
-- name    : Kyprianou.Ch10.LampertiRepair.original_ordered_inverse_stopped_history_carries_reverse_observations
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:25:05.765226+00:00
-- url     : https://prove2.me/theorems/53ac1ee8-3f68-587b-b534-68f8d75adf3c
-- title:
--   The true ordered operational stopped history carries the actual reverse observations
-- statement:
--   Stopped histories are increasing by the true inverse ordering, and each true extended stopped evaluation admits the required measurable version.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Process.Stopping
open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.original_ordered_inverse_stopped_history_carries_reverse_observations {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration Time m) (Y : Time → Ω → Mass)
    (hAd : ∀ t, Measurable[F.rightCont t] (Y t))
    (hRC : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => Y s w) (Ici t) t)
    (θ : Mass → Ω → Mass) (hθ : ∀ a, IsStoppingTime F.rightCont (θ a))
    (hMon : ∀ w, Monotone (fun a => θ a w)) :
    ∃ G : Filtration Time m, ∃ V : Time → Ω → Mass,
      (∀ a, G a = (hθ (a : Mass)).measurableSpace) ∧
      (∀ a, Measurable[G a] (V a)) ∧
      ∀ a : Time, V a =ᵐ[P] fun w =>
        if θ a w = ⊤ then 0 else Y (θ a w).toNNReal w := by
  sorry
