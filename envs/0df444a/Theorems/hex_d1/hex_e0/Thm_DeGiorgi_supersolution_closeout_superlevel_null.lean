-- Prove2me | Theorems.hex_d1.hex_e0.Thm_DeGiorgi_supersolution_closeout_superlevel_null
-- name    : DeGiorgi.supersolution_closeout_superlevel_null
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:19:50.47423+00:00
-- url     : https://prove2.me/theorems/d1e0ef40-f3b5-51cd-a905-d27cb21623b4
-- title:
--   De Giorgi: supersolution closeout superlevel null
-- statement:
--   The De Giorgi construction uses the supersolution closeout superlevel null property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseIteration.lean#L479-L693
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseIteration.lean#L479-L693

import Definitions.hex_a5.hex_2b.Def_DeGiorgi_Supersolutions_InverseOneStep
import Definitions.hex_3b.hex_8f.Def_DeGiorgi_Supersolutions_InverseIteration
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))

theorem DeGiorgi.supersolution_closeout_superlevel_null
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hiter :
      ∀ n,
        IntegrableOn (fun x => |(u x)⁻¹| ^ moserExponentSeq d p₀ n)
          (Metric.ball (0 : E) (moserRadius n)) volume ∧
        superIterNormInv (d := d) (u := u) p₀ n ≤
          ((C_weakHarnack0 d * (A.1.Λ * p₀ ^ 2 + 1) ^ ((d : ℝ) / 2)) ^
            (1 / p₀)) *
            superIterNormInv (d := d) (u := u) p₀ 0)
    {c : ℝ}
    (hc :
      (C_weakHarnack0 d * (A.1.Λ * p₀ ^ 2 + 1) ^ ((d : ℝ) / 2) *
        ∫ x in Metric.ball (0 : E) 1, |(u x)⁻¹| ^ p₀ ∂volume) ^
          (1 / 2 : ℝ) < c) :
    (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))).real
      {x | c ≤ |(u x)⁻¹| ^ (p₀ / 2 : ℝ)} = 0 := by sorry
