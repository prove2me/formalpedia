-- Prove2me | Theorems.hex_4d.hex_34.Thm_MarkovScattering_GraphMomentum_Polygon_bubbleMomentumDifference_integrable
-- name    : MarkovScattering.GraphMomentum.Polygon.bubbleMomentumDifference_integrable
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:26:02.108108+00:00
-- url     : https://prove2.me/theorems/4d34f092-fbae-51b5-a896-150b190a73ea
-- title:
--   Zero-momentum subtraction makes the massive 4D scalar bubble integrable
-- statement:
--   For positive masses a and b and any fixed external momentum p in ℝ⁴, the integrand Gₐ(k)[Gᵦ(k+p)−Gᵦ(k)] is Lebesgue integrable over ℝ⁴, where Gₘ(k)=(m²+Σⱼkⱼ²)⁻¹.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/GraphMomentumBubbleMomentumSubtraction.lean#L87-L131

import Definitions.hex_db.hex_1b.Def_MarkovScattering_MomentumSubtractedBubble

set_option autoImplicit false
open MeasureTheory MarkovScattering.GraphMomentum.Polygon
open scoped BigOperators
noncomputable section

theorem MarkovScattering.GraphMomentum.Polygon.bubbleMomentumDifference_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : Fin 4 → ℝ) : Integrable (bubbleMomentumDifference a b p) := by sorry
