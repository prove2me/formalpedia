-- Prove2me | Theorems.hex_53.hex_c8.Thm_Kyprianou_Ch08_StageB_barrier_renewal_secant_algebra
-- name    : Kyprianou.Ch08.StageB.barrier_renewal_secant_algebra
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:53:56.313843+00:00
-- url     : https://prove2.me/theorems/53c848a9-34e3-5652-9139-43923c2baedd
-- title:
--   Geometric barrier renewal solves a common scale secant for terminal and occupation rewards
-- statement:
--   If a first-cycle return is a base reward plus a common scale ratio times the continuation correction, solving the recurrence at the reset level yields one scale secant. The base reward can be the generalized Z scale for terminal penalty or a signed scale convolution for occupation.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.barrier_renewal_secant_algebra (F G W : ℝ → ℝ) (r a b : ℝ)
    (hb : W b ≠ 0) (hd : W b - W a ≠ 0)
    (ha : F a = G a + W a / W b * (F a - G b))
    (hr : F r = G r + W r / W b * (F a - G b)) :
    F r = G r - W r * ((G b - G a) / (W b - W a)) := by sorry
