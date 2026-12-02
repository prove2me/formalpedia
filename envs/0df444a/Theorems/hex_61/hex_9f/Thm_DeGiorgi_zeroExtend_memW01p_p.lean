-- Prove2me | Theorems.hex_61.hex_9f.Thm_DeGiorgi_zeroExtend_memW01p_p
-- name    : DeGiorgi.zeroExtend_memW01p_p
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:07:32.514139+00:00
-- url     : https://prove2.me/theorems/619fc69f-e3a2-50b1-afc8-c755d08d9171
-- title:
--   De Giorgi: zero Extend mem W01p p
-- statement:
--   Zero-extension of a compactly supported local `W₀^{1,p}` witness to all of
--   `ℝ^d`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/RoughInput.lean#L371-L444
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/RoughInput.lean#L371-L444

import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.zeroExtend_memW01p_p
    {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p)
    {v : E → ℝ}
    (hv : MemW01p (ENNReal.ofReal p) v Ω) :
    MemW01p (ENNReal.ofReal p) (Ω.indicator v) Set.univ := by sorry
