-- Prove2me | Theorems.hex_c6.hex_a0.Thm_Kyprianou_Ch05_creepingSupFromWindowBoundsV1
-- name    : Kyprianou.Ch05.creepingSupFromWindowBoundsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:33:37.273717+00:00
-- url     : https://prove2.me/theorems/c6a0960e-ac1a-486f-98b4-88412348faf5
-- title:
--   creepingSupFromWindowBoundsV1
-- statement:
--   If the creeping mass at a fixed positive level is bounded by its arbitrarily accurate backward-window mass times the near-zero supremum, that supremum must equal one for every positive width.
-- source:
--   Kyprianou (2006), Chapter 5, Lemmas 5.10–5.11

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.creepingSupFromWindowBoundsV1
    (p : ℝ → ℝ) (x : ℝ) (hx : 0 < x) (hp : 0 < p x)
    (hrange : ∀ y : ℝ, 0 ≤ p y ∧ p y ≤ 1)
    (hbound : ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      p x ≤ (p x+δ)*sSup (p '' Ioo (0 : ℝ) ε)) :
    Tendsto (fun ε : ℝ => sSup (p '' Ioo (0 : ℝ) ε))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 1) := by sorry
