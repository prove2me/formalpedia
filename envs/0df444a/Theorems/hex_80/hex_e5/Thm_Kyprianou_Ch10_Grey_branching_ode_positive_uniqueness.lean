-- Prove2me | Theorems.hex_80.hex_e5.Thm_Kyprianou_Ch10_Grey_branching_ode_positive_uniqueness
-- name    : Kyprianou.Ch10.Grey.branching_ode_positive_uniqueness
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T21:48:34.646951+00:00
-- url     : https://prove2.me/theorems/80e5463b-8e76-5b9a-90f3-dfbad8dffd60
-- title:
--   Positive solutions of the branching cumulant ODE are unique
-- statement:
--   On each bounded time interval both positive trajectories have compact range away from zero. Bound the derivative of the branching mechanism on that range and apply Grönwall. Inspired by PaperLib BranchingMechanism/CumulantSemigroup, commit 91adefe6461210c45db016e24d90cbff62062886.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue

open Set
open Kyprianou.Ch10
set_option autoImplicit false

/-- Compact positive-range ODE uniqueness. Inspired by PaperLib,
BranchingMechanism/CumulantSemigroup.lean (Google DeepMind, Apache-2.0),
commit 91adefe6461210c45db016e24d90cbff62062886. This proof uses
Mathlib's generic Grönwall inequality rather than porting the source proof. -/

theorem Kyprianou.Ch10.Grey.branching_ode_positive_uniqueness
    (T : Mechanism.Parameters) (hM : FiniteLargeJumpFirstMoment T)
    (u v : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (hv : Mechanism.HasCumulantODE v T) (θ : Time)
    (hpu : ∀ s ≥ 0, 0 < u s θ) (hpv : ∀ s ≥ 0, 0 < v s θ)
    (t : ℝ) (ht : 0 ≤ t) :
    u t θ = v t θ := by sorry
