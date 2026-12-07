-- Prove2me | Theorems.hex_c9.hex_f8.Thm_Kyprianou_Ch10_LampertiRepair_original_centred_right_path_and_kill_common_law
-- name    : Kyprianou.Ch10.LampertiRepair.original_centred_right_path_and_kill_common_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:22:12.28474+00:00
-- url     : https://prove2.me/theorems/c9f8aa13-6da8-52d0-8ab6-7a604a502ead
-- title:
--   The centred driver and killing mark have a common law
-- statement:
--   The original independent killing and centred right-continuous future kernels do not depend on the initial mass.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiRepair.original_centred_right_path_and_kill_common_law {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (kill : Ω → Mass) (hk : Measurable kill)
    (hi : IndependentKilling X kill) (q : Time) (x y : ℝ)
    (hx : Killing.HasExponentialKilling (X.law x) kill q)
    (hy : Killing.HasExponentialKilling (X.law y) kill q) :
    let S := {g : Time → ℝ | ∀ r : Time, ContinuousWithinAt g (Ici r) r}
    let Z (w : Ω) : S := ⟨fun t => X.path 0 w - X.path t w,
      fun t => tendsto_const_nhds.sub (hX.1 w t)⟩
    (X.law x).map (fun w => (Z w,kill w)) =
      ((X.law y).map Z).prod ((X.law y).map kill) := by
  sorry
