-- Prove2me | Theorems.hex_bd.hex_8c.Thm_DeGiorgi_sobolev_of_approx
-- name    : DeGiorgi.sobolev_of_approx
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:34:42.403481+00:00
-- url     : https://prove2.me/theorems/bd8cd4dd-4496-5270-a22b-d9a394b76038
-- title:
--   De Giorgi: sobolev of approx
-- statement:
--   The main whole-space Sobolev inequality for functions approximated by
--   smooth compactly supported functions.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WholeSpaceSobolev.lean#L275-L460
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WholeSpaceSobolev.lean#L275-L460

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.sobolev_of_approx {p : ℝ} (hp : 1 ≤ p) (hpd : p < (d : ℝ))
    {u : E → ℝ} {G : E → E}
    (hu_aesm : AEStronglyMeasurable u volume)
    (hG_comp_aesm : ∀ i : Fin d, AEStronglyMeasurable (fun x => G x i) volume)
    (φ : ℕ → E → ℝ)
    (hφ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n))
    (hφ_cpt : ∀ n, HasCompactSupport (φ n))
    (hφ_fun : Tendsto (fun n => eLpNorm (fun x => φ n x - u x) (ENNReal.ofReal p) volume)
      atTop (nhds 0))
    (hφ_grad : ∀ i : Fin d, Tendsto (fun n => eLpNorm
      (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - G x i)
      (ENNReal.ofReal p) volume) atTop (nhds 0)) :
    eLpNorm u (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) volume ≤
    ENNReal.ofReal (C_gns d p) *
      eLpNorm (fun x => ‖G x‖) (ENNReal.ofReal p) volume := by sorry
