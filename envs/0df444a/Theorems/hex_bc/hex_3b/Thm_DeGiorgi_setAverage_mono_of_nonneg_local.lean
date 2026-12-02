-- Prove2me | Theorems.hex_bc.hex_3b.Thm_DeGiorgi_setAverage_mono_of_nonneg_local
-- name    : DeGiorgi.setAverage_mono_of_nonneg_local
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:35:37.904508+00:00
-- url     : https://prove2.me/theorems/bc3bee73-7e74-5ad8-93da-97c98a8da099
-- title:
--   De Giorgi: set Average mono of nonneg local
-- statement:
--   The De Giorgi construction uses the set Average mono of nonneg local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L1959-L1968
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L1959-L1968

import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)
omit [NeZero d]

theorem DeGiorgi.setAverage_mono_of_nonneg_local
    {f g : E → ℝ} {s : Set E}
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hg_int : IntegrableOn g s volume)
    (hfg : ∀ᵐ x ∂(volume.restrict s), f x ≤ g x) :
    (⨍ x in s, f x ∂volume) ≤ ⨍ x in s, g x ∂volume := by sorry
