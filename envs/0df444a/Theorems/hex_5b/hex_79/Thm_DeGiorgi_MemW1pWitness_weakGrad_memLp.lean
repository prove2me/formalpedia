-- Prove2me | Theorems.hex_5b.hex_79.Thm_DeGiorgi_MemW1pWitness_weakGrad_memLp
-- name    : DeGiorgi.MemW1pWitness.weakGrad_memLp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:39:42.218155+00:00
-- url     : https://prove2.me/theorems/5b799959-f5a5-5911-8ee1-d32695cf8c3b
-- title:
--   Mem W1p Witness: weak Grad mem Lp
-- statement:
--   The weak gradient field of a witness lies in `L^p(Ω)` as a Euclidean-space
--   valued map.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/Witnesses.lean#L307-L313
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/Witnesses.lean#L307-L313

import Definitions.hex_0e.hex_8c.Def_DeGiorgi_SobolevSpace_WeakDerivatives
import Definitions.hex_e0.hex_bd.Def_DeGiorgi_SobolevSpace_Witnesses
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]

theorem DeGiorgi.MemW1pWitness.weakGrad_memLp
    {p : ℝ≥0∞} {Ω : Set E} {f : E → ℝ} {μ : Measure E}
    (hw : MemW1pWitness p f Ω μ) :
    MemLp hw.weakGrad p (μ.restrict Ω) := by sorry
