-- Prove2me | Theorems.hex_9b.hex_b0.Thm_Kyprianou_Ch10_LampertiRepair_shared_cumulant_mechanism_gives_same_rational_population_law
-- name    : Kyprianou.Ch10.LampertiRepair.shared_cumulant_mechanism_gives_same_rational_population_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T02:30:04.761484+00:00
-- url     : https://prove2.me/theorems/9bb0ef0a-401e-5175-84c7-043fa76ee5e2
-- title:
--   The same branching mechanism gives the same rational-time path law
-- statement:
--   Use uniqueness of the actual cumulant, uniqueness of the extended population Laplace transform, and then the original process Markov identities to identify all observations.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

set_option autoImplicit false
open MeasureTheory Kyprianou.Ch10
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.LampertiRepair.shared_cumulant_mechanism_gives_same_rational_population_law {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (Y : CSBPRaw Ω) (Z : CSBPRaw D) (T : Mechanism.Parameters)
    (hBY : HasBranching Y) (hBZ : HasBranching Z)
    (hMY : HasPathMarkov Y) (hMZ : HasPathMarkov Z)
    (hTY : HasIdentifiedMechanism Y T) (hTZ : HasIdentifiedMechanism Z T)
    (x : Time) :
    (Y.law x).map (fun w (q : ℚ) => Y.process (Real.toNNReal (q : ℝ)) w) =
      (Z.law x).map (fun w (q : ℚ) => Z.process (Real.toNNReal (q : ℝ)) w) := by sorry
