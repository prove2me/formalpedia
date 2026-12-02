-- Prove2me | Theorems.hex_8a.hex_6c.Thm_P2M_DeGiorgi_one_le_C_crossover__dc54bb7df5b0
-- name    : P2M_DeGiorgi_one_le_C_crossover__dc54bb7df5b0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:44:55.474284+00:00
-- url     : https://prove2.me/theorems/8a6caba2-a613-54a3-9ab9-9edb98b26ab0
-- title:
--   P2 M De Giorgi one le C crossover  dc54bb7df5b0: P2 M De Giorgi one le C crossover  dc54bb7df5b0
-- statement:
--   The P2 M De Giorgi one le C crossover  dc54bb7df5b0 construction uses the P2 M De Giorgi one le C crossover  dc54bb7df5b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ProductBound.lean#L637-L638
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ProductBound.lean#L637-L638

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

theorem P2M_DeGiorgi_one_le_C_crossover__dc54bb7df5b0 : 1 ≤ C_crossover' (d := d) := by sorry

alias «DeGiorgi».«one_le_C_crossover'» := P2M_DeGiorgi_one_le_C_crossover__dc54bb7df5b0
