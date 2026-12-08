-- Prove2me | Theorems.hex_5c.hex_e1.Thm_Noba2018_Periodic_Bridges_common_law_of_almost_sure_limit
-- name    : Noba2018.Periodic.Bridges.common_law_of_almost_sure_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:08:54.815472+00:00
-- url     : https://prove2.me/theorems/5ce18edb-2ea5-5f50-acd3-f8d500c5ecc6
-- title:
--   Common law under almost-sure convergence
-- statement:
--   Bounded continuous functions and dominated convergence preserve the common law along an almost-sure limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.common_law_of_almost_sure_limit {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [TopologicalSpace E] [HasOuterApproxClosed E] [BorelSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] (ν : Measure E) [IsFiniteMeasure ν]
    (Y : ℕ → Ω → E) (Z : Ω → E) (hY : ∀ n, Measurable (Y n)) (hZ : Measurable Z)
    (hLaw : ∀ n, P.map (Y n) = ν)
    (hlim : ∀ᵐ w ∂P, Tendsto (fun n => Y n w) atTop (𝓝 (Z w))) :
    P.map Z = ν := by sorry
