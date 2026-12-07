-- Prove2me | Theorems.hex_b9.hex_be.Thm_Helfgott_phi_mass_Ioo_le
-- name    : Helfgott.phi_mass_Ioo_le
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-07T14:19:22.496481+00:00
-- url     : https://prove2.me/theorems/b9be337f-0cbe-59f6-a340-b8c13dc20207
-- title:
--   Mass of Mellin weight phi on (0,w0)
-- statement:
--   Mass bound for the Mellin weight phi(w) = w^2 exp(-w^2/2) on the interval (0, w0).
--
--   For every w0 >= 0, the integral of phi over (0, w0) is at most w0^3 / 3. This follows from the pointwise inequality exp(-w^2/2) <= 1 and the elementary integral of w^2. The bound is the small-w contribution in the level-wise minor-arc estimate for the eta_* exponential sum.
-- source:
--   calr3/ternary-goldbach PhiIntegrals.lean integral_phi_Ioo_le

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open Real Set MeasureTheory Filter Topology

namespace Helfgott

theorem phi_mass_Ioo_le {w₀ : ℝ} (hw₀ : 0 ≤ w₀) :
    (∫ w in Set.Ioo 0 w₀, phi w) ≤ w₀ ^ 3 / 3 := by sorry

end Helfgott
