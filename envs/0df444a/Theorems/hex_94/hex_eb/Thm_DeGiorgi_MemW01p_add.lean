-- Prove2me | Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
-- name    : DeGiorgi.MemW01p.add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:39:35.844086+00:00
-- url     : https://prove2.me/theorems/94ebbf8e-6265-5edc-9d9d-d7d981b0d20b
-- title:
--   Mem W01p: add
-- statement:
--   `H₀¹(Ω)` is closed under addition.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/Witnesses.lean#L332-L440
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/Witnesses.lean#L332-L440

import Definitions.hex_0e.hex_8c.Def_DeGiorgi_SobolevSpace_WeakDerivatives
import Definitions.hex_e0.hex_bd.Def_DeGiorgi_SobolevSpace_Witnesses
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.MemW01p.add
    {Ω : Set E} {u v : E → ℝ}
    (hu : MemW01p 2 u Ω) (hv : MemW01p 2 v Ω) :
    MemW01p 2 (fun x => u x + v x) Ω := by sorry
