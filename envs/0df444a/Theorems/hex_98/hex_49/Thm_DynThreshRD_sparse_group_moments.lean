-- Prove2me | Theorems.hex_98.hex_49.Thm_DynThreshRD_sparse_group_moments
-- name    : DynThreshRD.sparse_group_moments
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:23:45.76662+00:00
-- url     : https://prove2.me/theorems/9849858f-15ca-518e-98c9-80c6333b1ad9
-- title:
--   First and second localized moments at an active visit
-- statement:
--   For each group and regression coordinate (including the intercept), the normalized observation is measurable and square integrable. Its expectation is the fixed group moment. Its second moment is a fixed profile integral divided by the cube of the active bandwidth.
-- source:
--   Ghosh–Wager, https://arxiv.org/pdf/2512.15244v2, empirical moments in (C.1), evaluated at active periods of the one-visit design.

import Theorems.hex_70.hex_52.Thm_DynThreshRD_sparse_window_integral
import Theorems.hex_6a.hex_b1.Thm_DynThreshRD_sparse_label_slice
open scoped ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped ENNReal Topology

namespace DynThreshRD
open SparseDesign in
theorem sparse_group_moments (t : ℕ) (ha : active t) (b : Bool) (i : Option (Fin 3)) :
    Measurable (unitMoment t b i) ∧ Integrable (fun ω => unitMoment t b i ω ^ 2) (law model 0) ∧
    (∫ ω, unitMoment t b i ω ∂law model 0) = groupMoment b i ∧
    (∫ ω, unitMoment t b i ω ^2 ∂law model 0) =
      ((if b then 1/4 else 1/2) * ∫ u, profile b u * (triangle u * mult i u)^2) / width t ^ 3 := by sorry
end DynThreshRD
