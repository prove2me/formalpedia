-- Prove2me | Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
-- name    : DeGiorgi.MemW01p.sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:39:41.997605+00:00
-- url     : https://prove2.me/theorems/b69b17db-ea11-54c7-a766-d6ed4e89d4e1
-- title:
--   Mem W01p: sub
-- statement:
--   `H₀¹(Ω)` is closed under subtraction.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/Witnesses.lean#L516-L520
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/Witnesses.lean#L516-L520

import Definitions.hex_0e.hex_8c.Def_DeGiorgi_SobolevSpace_WeakDerivatives
import Definitions.hex_e0.hex_bd.Def_DeGiorgi_SobolevSpace_Witnesses
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.MemW01p.sub
    {Ω : Set E} {u v : E → ℝ}
    (hu : MemW01p 2 u Ω) (hv : MemW01p 2 v Ω) :
    MemW01p 2 (fun x => u x - v x) Ω := by sorry
