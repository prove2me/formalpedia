-- Prove2me | Theorems.hex_5b.hex_16.Thm_DeGiorgi_exists_smooth_compactSupport_W1p_approx_univ
-- name    : DeGiorgi.exists_smooth_compactSupport_W1p_approx_univ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:43:31.908849+00:00
-- url     : https://prove2.me/theorems/5b161760-b859-5fad-b673-e6e68b1f4faa
-- title:
--   De Giorgi: exists smooth compact Support W1p approx univ
-- statement:
--   Global smooth compactly supported approximation of a compactly supported
--   `W^{1,p}` function on `ℝ^d`, in the finite-`p` regime.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/Approximation.lean#L1035-L1180
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/Approximation.lean#L1035-L1180

import Definitions.hex_e0.hex_bd.Def_DeGiorgi_SobolevSpace_Witnesses
import Definitions.hex_be.hex_8a.Def_DeGiorgi_SobolevSpace_Approximation
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.exists_smooth_compactSupport_W1p_approx_univ
    {p : ℝ} (hp : 1 < p)
    {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u Set.univ)
    (hu_compact : HasCompactSupport u) :
    ∃ φ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      (∀ n, HasCompactSupport (φ n)) ∧
      (∀ n,
        tsupport (φ n) ⊆
          Metric.cthickening (shrinkingBump (d := d) n).rOut (tsupport u)) ∧
      Tendsto
        (fun n => eLpNorm (fun x => φ n x - u x) (ENNReal.ofReal p) volume)
        atTop (nhds 0) ∧
      (∀ i : Fin d,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
              (ENNReal.ofReal p) volume)
          atTop (nhds 0)) := by sorry
