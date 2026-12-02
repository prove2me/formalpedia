-- Prove2me | Theorems.hex_4a.hex_a6.Thm_DeGiorgi_invPower_half_memLp_of_integrableOn
-- name    : DeGiorgi.invPower_half_memLp_of_integrableOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:12:43.941159+00:00
-- url     : https://prove2.me/theorems/4aa67446-d434-5870-b5ac-10c512920b92
-- title:
--   De Giorgi: inv Power half mem Lp of integrable On
-- statement:
--   The De Giorgi construction uses the inv Power half mem Lp of integrable On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/RegularizationSupport.lean#L276-L300
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/RegularizationSupport.lean#L276-L300

import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 200000
omit [NeZero d]

theorem DeGiorgi.invPower_half_memLp_of_integrableOn
    {Ω : Set E} {u : E → ℝ} {p : ℝ}
    (hp : 0 ≤ p)
    (hu : MemW1pWitness 2 u Ω)
    (hpInt : IntegrableOn (fun x => |(u x)⁻¹| ^ p) Ω volume) :
    MemLp (fun x => |(u x)⁻¹| ^ (p / 2)) 2 (volume.restrict Ω) := by sorry
