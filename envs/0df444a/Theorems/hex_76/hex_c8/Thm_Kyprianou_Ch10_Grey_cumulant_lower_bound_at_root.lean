-- Prove2me | Theorems.hex_76.hex_c8.Thm_Kyprianou_Ch10_Grey_cumulant_lower_bound_at_root
-- name    : Kyprianou.Ch10.Grey.cumulant_lower_bound_at_root
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:03:30.435625+00:00
-- url     : https://prove2.me/theorems/76c873f5-1afb-5d5d-9fb6-4ce261429d5f
-- title:
--   Large initial Laplace parameters keep the cumulant above the root
-- statement:
--   A convex chord gives a linear upper bound on the mechanism immediately above the root. Apply the integrating-factor barrier to the actual cumulant flow.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Convex.Slope

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.cumulant_lower_bound_at_root (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (r : Time)
    (h0 : Mechanism.psi T r = 0) (t : Time) :
    ∀ᶠ θ : Time in atTop, (r : ℝ) ≤ u (t : ℝ) θ := by sorry
