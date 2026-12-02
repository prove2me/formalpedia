-- Prove2me | Theorems.hex_a3.hex_91.Thm_PowerOfDUniversality_Fluid_occupancy_recursion
-- name    : PowerOfDUniversality.Fluid.occupancy_recursion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:12:35.297499+00:00
-- url     : https://prove2.me/theorems/a3911214-2cd7-57c2-99af-6d5ad08e2ed0
-- title:
--   Occupancy balance $Q_i(t)=Q_i(0)+A_i(t)-D_i(t)$ (eq. 4.6)
-- statement:
--   **Occupancy balance (eq. (4.6) of the paper).** Consider the $N$-server system with buffer $b\ge 1$ built by uniformization, run under an arbitrary dispatch scheme $\Pi$. For a level $i$ with $1\le i\le b$ let
--
--   1. $Q_i(t)$ be the number of servers with at least $i$ tasks at time $t$,
--   2. $A_i(t)$ be the number of arrivals in $[0,t]$ that are assigned to a server with exactly $i-1$ tasks,
--   3. $D_i(t)$ be the number of departures in $[0,t]$ from a server with exactly $i$ tasks.
--
--   Then, pathwise, for every $t$,
--
--   $$Q_i(t)=Q_i(0)+A_i(t)-D_i(t),\qquad i=1,\dots,b .$$
--
--   This is the bookkeeping identity on which the martingale representation (4.8) and every fluid-limit argument rest: the only way $Q_i$ changes is that a server moves from $i-1$ to $i$ tasks (an arrival to level $i$) or from $i$ to $i-1$ tasks (a departure from level $i$).
--
--   **Formalization Note.** The identity is stated in $\mathbb N$ as $Q_i(t)+D_i(t)=Q_i(0)+A_i(t)$, for any scheme (no admissibility assumption is needed), for every sample point and every real $t$.
-- source:
--   Mukherjee, Borst, van Leeuwaarden, Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, Section 4.1, p. 17, eq. (4.6) (label eq:recursion)

import Mathlib
import Definitions.hex_57.hex_23.Def_PowerOfDUniversality_Fluid_Model

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Fluid

theorem occupancy_recursion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} {b : ℕ∞}
    {lam : ℝ} (sys : System P N b lam) (pol : Scheme) (ω : Ω) (t : ℝ) (i : ℕ) (hi1 : 1 ≤ i)
    (hib : (i : ℕ∞) ≤ b) :
    sys.occ pol ω t i + sys.departuresFrom pol ω t i = sys.Q0 ω i + sys.arrivalsTo pol ω t i := by sorry

end PowerOfDUniversality.Fluid
