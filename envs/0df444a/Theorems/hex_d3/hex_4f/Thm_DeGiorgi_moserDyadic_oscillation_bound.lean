-- Prove2me | Theorems.hex_d3.hex_4f.Thm_DeGiorgi_moserDyadic_oscillation_bound
-- name    : DeGiorgi.moserDyadic_oscillation_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T01:01:00.461351+00:00
-- url     : https://prove2.me/theorems/d34f4c3d-2bd1-597f-8668-c023ffb5675f
-- title:
--   De Giorgi: moser Dyadic oscillation bound
-- statement:
--   The De Giorgi construction uses the moser Dyadic oscillation bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L678-L769
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L678-L769

import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))

theorem DeGiorgi.moserDyadic_oscillation_bound
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hsol : IsSolution A.1 u)
    (hInt : IntegrableOn (fun z => |u z| ^ p₀) (Metric.ball (0 : E) 1) volume)
    {x : E} (hx : x ∈ Metric.ball (0 : E) (1 / 2 : ℝ)) :
    ∀ n : ℕ,
      moserDyadicEssSup u x n - moserDyadicEssInf u x n ≤
        (1 - moserDecayAlpha A) ^ n *
          ((C_holder_Moser d / 32) * moserHolderNorm A u p₀) := by sorry
