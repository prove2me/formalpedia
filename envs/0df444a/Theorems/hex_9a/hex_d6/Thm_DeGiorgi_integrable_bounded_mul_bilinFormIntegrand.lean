-- Prove2me | Theorems.hex_9a.hex_d6.Thm_DeGiorgi_integrable_bounded_mul_bilinFormIntegrand
-- name    : DeGiorgi.integrable_bounded_mul_bilinFormIntegrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:06:30.277003+00:00
-- url     : https://prove2.me/theorems/9ad6b7a1-842d-5f4c-8b61-273cc6928954
-- title:
--   De Giorgi: integrable bounded mul bilin Form Integrand
-- statement:
--   Integrability of a bounded scalar times the bilinear-form integrand.
--
--   If `|f(x)| ≤ C` everywhere and the bilinear-form integrand `⟪A∇u,∇u⟫` is
--   integrable (which it always is for `u ∈ W^{1,2}`), then `f · ⟪A∇u,∇u⟫` is
--   integrable. This is a key API lemma for the Caccioppoli/Moser absorption argument.
--
--   Proved in a standalone context to keep elaboration manageable in the presence of
--   `WithLp`/`PiLp` coercions.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/WeightedEstimates.lean#L374-L395
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/WeightedEstimates.lean#L374-L395

import Definitions.hex_03.hex_a7.Def_DeGiorgi_WeakFormulation_ExistenceTheory
import Definitions.hex_af.hex_d9.Def_DeGiorgi_WeakFormulation_WeightedEstimates
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.integrable_bounded_mul_bilinFormIntegrand
    {Ω : Set E}
    {u : E → ℝ} {f : E → ℝ} {C : ℝ}
    (A : EllipticCoeff d Ω)
    (hu : MemW1pWitness 2 u Ω)
    (hf_meas : AEStronglyMeasurable f (volume.restrict Ω))
    (hf_bound : ∀ x, |f x| ≤ C) :
    Integrable (fun x => f x * bilinFormIntegrandOfCoeff A hu hu x) (volume.restrict Ω) := by sorry
