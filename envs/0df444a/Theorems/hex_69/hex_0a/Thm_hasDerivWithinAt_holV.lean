-- Prove2me | Theorems.hex_69.hex_0a.Thm_hasDerivWithinAt_holV
-- name    : hasDerivWithinAt_holV
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:40:23.495461+00:00
-- url     : https://prove2.me/theorems/690a1c6c-0ab8-5866-922e-24dd7a55b259
-- title:
--   has Deriv Within At hol V: has Deriv Within At hol V
-- statement:
--   The radial derivative of the holonomy: `∂_r V_r = V_r ∫₀^{2π} W_r^* (∂_r C_θ) W_r dθ`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L591-L703
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L591-L703

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)

theorem hasDerivWithinAt_holV (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt (holV G k) (holV G k r * ∫ t in (0 : ℝ)..(2 * π),
      star (holW G k r t) * coefOf k (dMix G r t) * holW G k r t) (Ico 0 1) r := by sorry
