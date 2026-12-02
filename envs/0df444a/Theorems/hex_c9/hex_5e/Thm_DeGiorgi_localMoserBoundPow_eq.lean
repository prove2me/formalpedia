-- Prove2me | Theorems.hex_c9.hex_5e.Thm_DeGiorgi_localMoserBoundPow_eq
-- name    : DeGiorgi.localMoserBoundPow_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:52:27.258826+00:00
-- url     : https://prove2.me/theorems/c95e8186-352a-5243-9f3b-534d4c49ebc8
-- title:
--   De Giorgi: local Moser Bound Pow eq
-- statement:
--   The De Giorgi construction uses the local Moser Bound Pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/LocalBounds.lean#L302-L377
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/LocalBounds.lean#L302-L377

import Definitions.hex_03.hex_b3.Def_DeGiorgi_Harnack
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Topology.Order.Lattice
import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))

theorem DeGiorgi.localMoserBoundPow_eq
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀) :
    (localMoserPrefactor (d := d) p₀ * moserHolderNorm A u p₀) ^ p₀ =
      C_Moser d * (2 : ℝ) ^ (d : ℝ) *
        A.1.Λ ^ ((d : ℝ) / 2) *
        (p₀ / (p₀ - 1)) ^ (d : ℝ) *
        (∫ z in Metric.ball (0 : E) 1, |u z| ^ p₀ ∂volume) := by sorry
