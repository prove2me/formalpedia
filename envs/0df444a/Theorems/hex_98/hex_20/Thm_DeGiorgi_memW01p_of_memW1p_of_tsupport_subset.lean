-- Prove2me | Theorems.hex_98.hex_20.Thm_DeGiorgi_memW01p_of_memW1p_of_tsupport_subset
-- name    : DeGiorgi.memW01p_of_memW1p_of_tsupport_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:43:31.716191+00:00
-- url     : https://prove2.me/theorems/9820fa36-9de6-5bc6-8ae5-cbe83b8c7f5a
-- title:
--   De Giorgi: mem W01p of mem W1p of tsupport subset
-- statement:
--   Localization by compact support: a finite-`p` Sobolev function whose
--   support is compactly contained in an open set belongs to `W₀^{1,p}`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/Approximation.lean#L1443-L1506
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/Approximation.lean#L1443-L1506

import Definitions.hex_e0.hex_bd.Def_DeGiorgi_SobolevSpace_Witnesses
import Definitions.hex_be.hex_8a.Def_DeGiorgi_SobolevSpace_Approximation
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.memW01p_of_memW1p_of_tsupport_subset
    {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p) {u : E → ℝ}
    (hu : MemW1p (ENNReal.ofReal p) u Ω)
    (hu_compact : HasCompactSupport u)
    (hu_sub : tsupport u ⊆ Ω) :
    MemW01p (ENNReal.ofReal p) u Ω := by sorry
