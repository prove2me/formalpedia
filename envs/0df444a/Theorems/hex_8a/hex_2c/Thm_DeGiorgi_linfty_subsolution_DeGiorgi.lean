-- Prove2me | Theorems.hex_8a.hex_2c.Thm_DeGiorgi_linfty_subsolution_DeGiorgi
-- name    : DeGiorgi.linfty_subsolution_DeGiorgi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:34:24.428722+00:00
-- url     : https://prove2.me/theorems/8a2c6faa-cf32-5622-ac4a-c9892b306862
-- title:
--   De Giorgi: linfty subsolution De Giorgi
-- statement:
--   De Giorgi `L∞` bound for subsolutions on the unit ball.
--
--   The positive part is bounded almost everywhere on the half-ball by an explicit
--   coefficient-dependent constant times the `L²` size of `u₊` on `B₁`. The result
--   is stated as an a.e. bound rather than a pointwise supremum bound, since the
--   representative/continuity upgrade comes later in the theory.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L1167-L1228
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L1167-L1228

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.linfty_subsolution_DeGiorgi
    (hd : 2 < (d : ℝ))
    (A : EllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hsub : IsSubsolution A u)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ 2)
        (Metric.ball (0 : E) 1) volume) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))),
      max (u x) 0 ≤
        C_DeGiorgi_subsolution d A *
          Real.sqrt (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) := by sorry
