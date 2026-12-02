-- Prove2me | Theorems.hex_b8.hex_e9.Thm_P2M_DeGiorgi_C_crossover__spec_913f4e45362d
-- name    : P2M_DeGiorgi_C_crossover__spec_913f4e45362d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:45:02.816156+00:00
-- url     : https://prove2.me/theorems/b8e95d8d-7915-5510-8e25-3056826847d4
-- title:
--   P2 M De Giorgi C crossover  spec 913f4e45362d: P2 M De Giorgi C crossover  spec 913f4e45362d
-- statement:
--   The P2 M De Giorgi C crossover  spec 913f4e45362d construction uses the P2 M De Giorgi C crossover  spec 913f4e45362d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ProductBound.lean#L624-L635
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ProductBound.lean#L624-L635

import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability
import Definitions.hex_8b.hex_6d.Def_DeGiorgi_Crossover_ProductBound
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)

theorem P2M_DeGiorgi_C_crossover__spec_913f4e45362d :
    1 ≤ C_crossover' (d := d) ∧
    ∀ (_hd : 2 < (d : ℝ))
      (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
      {u : E → ℝ}
      (_hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
      (_hsuper : IsSupersolution A.1 u),
      (⨍ x in Metric.ball (0 : E) (1 / 2 : ℝ),
          |u x| ^ (c_crossover' d / A.1.Λ ^ ((1 : ℝ) / 2)) ∂volume) *
        (⨍ x in Metric.ball (0 : E) (1 / 2 : ℝ),
          |u x| ^ (-(c_crossover' d / A.1.Λ ^ ((1 : ℝ) / 2))) ∂volume) ≤ C_crossover' d := by sorry

alias «DeGiorgi».«C_crossover'_spec» := P2M_DeGiorgi_C_crossover__spec_913f4e45362d
