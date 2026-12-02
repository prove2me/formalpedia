-- Prove2me | Theorems.hex_5e.hex_97.Thm_DeGiorgi_memW01p_of_contDiff_hasCompactSupport
-- name    : DeGiorgi.memW01p_of_contDiff_hasCompactSupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:39:39.919151+00:00
-- url     : https://prove2.me/theorems/5e97d917-4c8c-5ab0-8071-0765583f8fe4
-- title:
--   De Giorgi: mem W01p of cont Diff has Compact Support
-- statement:
--   A smooth compactly supported function belongs to `W₀^{1,p}(ℝ^d)`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/Witnesses.lean#L523-L539
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/Witnesses.lean#L523-L539

import Definitions.hex_0e.hex_8c.Def_DeGiorgi_SobolevSpace_WeakDerivatives
import Definitions.hex_e0.hex_bd.Def_DeGiorgi_SobolevSpace_Witnesses
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.memW01p_of_contDiff_hasCompactSupport
    {p : ℝ≥0∞} {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_supp : HasCompactSupport f) :
    MemW01p p f Set.univ := by sorry
