-- Prove2me | Theorems.hex_a1.hex_2d.Thm_Kyprianou_Ch06_Bridges_lateInverseClockContactV2
-- name    : Kyprianou.Ch06.Bridges.lateInverseClockContactV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:23:13.810539+00:00
-- url     : https://prove2.me/theorems/a12d62dc-b39f-5257-ac7e-8bbaa1b57670
-- title:
--   First strict clock increase occurs at a contact
-- statement:
--   The finite first clock increase is a maximum contact if off-contact times admit a constant right interval and the clock cannot cross the observed level by an off-contact jump.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

/-- First strict increase is a contact if the clock is locally constant to
the right off the contact set and cannot jump upward away from contact. -/
theorem Kyprianou.Ch06.Bridges.lateInverseClockContactV2 {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega) (n r : NNReal)
    (hm : Monotone (fun t => L t w))
    (hr : excursionInverseClockV2 L (L n w) w = (r : WithTop NNReal))
    (hRight : ∀ t, X t w ≠ runningMaximum X t w →
      ∃ u : NNReal, t < u ∧ L u w = L t w)
    (hJump : ∀ t, n ≤ t → X t w ≠ runningMaximum X t w →
      (∀ v, v < t → L v w ≤ L n w) → L t w ≤ L n w) :
    X r w = runningMaximum X r w := by
  sorry
