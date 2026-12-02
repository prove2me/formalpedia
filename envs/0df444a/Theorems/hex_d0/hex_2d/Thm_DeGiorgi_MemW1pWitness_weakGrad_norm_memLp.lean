-- Prove2me | Theorems.hex_d0.hex_2d.Thm_DeGiorgi_MemW1pWitness_weakGrad_norm_memLp
-- name    : DeGiorgi.MemW1pWitness.weakGrad_norm_memLp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:39:42.101413+00:00
-- url     : https://prove2.me/theorems/d02de1c0-23de-5c36-b489-c710b8062f26
-- title:
--   Mem W1p Witness: weak Grad norm mem Lp
-- statement:
--   The Euclidean norm of the weak gradient lies in `L^p(Ω)`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/Witnesses.lean#L316-L321
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/Witnesses.lean#L316-L321

import Definitions.hex_0e.hex_8c.Def_DeGiorgi_SobolevSpace_WeakDerivatives
import Definitions.hex_e0.hex_bd.Def_DeGiorgi_SobolevSpace_Witnesses
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.MemW1pWitness.weakGrad_norm_memLp
    {p : ℝ≥0∞} {Ω : Set E} {f : E → ℝ} {μ : Measure E}
    (hw : MemW1pWitness p f Ω μ) :
    MemLp (fun x => ‖hw.weakGrad x‖) p (μ.restrict Ω) := by sorry
