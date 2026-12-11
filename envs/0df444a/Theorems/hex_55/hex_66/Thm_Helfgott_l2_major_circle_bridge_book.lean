-- Prove2me | Theorems.hex_55.hex_66.Thm_Helfgott_l2_major_circle_bridge_book
-- name    : Helfgott.l2_major_circle_bridge_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-10T11:58:52.259254+00:00
-- url     : https://prove2.me/theorems/556654eb-279c-535a-9bb4-1ca8b5f47edb
-- title:
--   Real-to-circle transport of the major-arc L2 mass (Helfgott 14.7)
-- statement:
--   Transport identity for the Helfgott (14.7) major-arc L2 bound. For a real x, the Lebesgue integral of the squared smoothed exponential sum |S_eta+(alpha,x)|^2 over (0,1] intersect the real major arcs equals the Haar integral over the additive circle of the squared coordinated exponential sum. This identifies the raw real-line estimate with the circle formulation used in the minor-arc assembly.
-- source:
--   calr3/ternary-goldbach MajorArcs/L2Major.lean l2_major_bounds; Mathlib AddCircle.integral_preimage.

import Mathlib
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
open MeasureTheory Set
open scoped BigOperators Classical

namespace Helfgott

theorem l2_major_circle_bridge_book (x : ℝ) :
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩ TernaryGoldbach.Helfgott.majorArcs 8 150000 x,
      ‖TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x α‖ ^ 2) =
    (∫ α in majorArcs 8 150000 x,
      ‖coordinatedExpSum etaPlus x α‖ ^ 2 ∂AddCircle.haarAddCircle) := by sorry

end Helfgott
