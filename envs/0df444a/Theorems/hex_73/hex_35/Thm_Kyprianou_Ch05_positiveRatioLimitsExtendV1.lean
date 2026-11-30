-- Prove2me | Theorems.hex_73.hex_35.Thm_Kyprianou_Ch05_positiveRatioLimitsExtendV1
-- name    : Kyprianou.Ch05.positiveRatioLimitsExtendV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:03:15.740091+00:00
-- url     : https://prove2.me/theorems/7335d8d0-b050-43b0-afc1-8ae66da15c3e
-- title:
--   Positive scale ratio limits at scales at least one extend to every positive scale
-- statement:
--   Positive scale ratio limits at scales at least one extend to every positive scale
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
open Filter Set
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.positiveRatioLimitsExtendV1 (Phi : Real → Real) (l : Filter Real)
    (hp : ∀ᶠ x in l, 0 < x) (hPhi : ∀ x, 0 < x → 0 < Phi x)
    (hscale : ∀ a, 0 < a → Tendsto (fun x => a*x) l l)
    (h : ∀ a, 1 ≤ a → ∃ r : Real, 0 < r ∧
      Tendsto (fun x => Phi (a*x)/Phi x) l (nhds r)) :
    ∀ a, 0 < a → ∃ r : Real, 0 < r ∧
      Tendsto (fun x => Phi (a*x)/Phi x) l (nhds r) := by sorry
