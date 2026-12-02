-- Prove2me | Theorems.hex_b9.hex_a8.Thm_DeGiorgi_supersolution_iteration_inverse
-- name    : DeGiorgi.supersolution_iteration_inverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:19:38.089181+00:00
-- url     : https://prove2.me/theorems/b9a8cf71-2a57-51dc-8d1c-1d5e5d1e7374
-- title:
--   De Giorgi: supersolution iteration inverse
-- statement:
--   Iteration of the inverse-power one-step bound by induction.
--
--   At each step, `supersolution_preMoser_inverse` provides the `Lᵖⁿ → Lᵖⁿ⁺¹` gain,
--   and we accumulate the product of step constants.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseIteration.lean#L54-L131
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseIteration.lean#L54-L131

import Definitions.hex_a5.hex_2b.Def_DeGiorgi_Supersolutions_InverseOneStep
import Definitions.hex_3b.hex_8f.Def_DeGiorgi_Supersolutions_InverseIteration
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))

theorem DeGiorgi.supersolution_iteration_inverse
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    (hpInt :
      IntegrableOn (fun x => |(u x)⁻¹| ^ p₀)
        (Metric.ball (0 : E) 1) volume) :
    ∀ n : ℕ,
      IntegrableOn (fun x => |(u x)⁻¹| ^ moserExponentSeq d p₀ n)
          (Metric.ball (0 : E) (moserRadius n)) volume ∧
        superIterNormInv (d := d) (u := u) p₀ n ≤
          (∏ i ∈ Finset.range n, superStepConstInv (d := d) A p₀ i) *
            superIterNormInv (d := d) (u := u) p₀ 0 := by sorry
