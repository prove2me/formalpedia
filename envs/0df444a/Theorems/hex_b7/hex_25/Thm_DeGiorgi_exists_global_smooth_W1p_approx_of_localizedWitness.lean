-- Prove2me | Theorems.hex_b7.hex_25.Thm_DeGiorgi_exists_global_smooth_W1p_approx_of_localizedWitness
-- name    : DeGiorgi.exists_global_smooth_W1p_approx_of_localizedWitness
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:08:31.554066+00:00
-- url     : https://prove2.me/theorems/b725bbce-3103-5923-83a5-facf6d4df24e
-- title:
--   De Giorgi: exists global smooth W1p approx of localized Witness
-- statement:
--   Global smooth compactly supported approximation for a local witness whose
--   support is already compactly contained in the source open set.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/RoughInput.lean#L448-L508
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/RoughInput.lean#L448-L508

import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.exists_global_smooth_W1p_approx_of_localizedWitness
    {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p)
    {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u Ω)
    (hu_compact : HasCompactSupport u)
    (hu_sub : tsupport u ⊆ Ω) :
    ∃ ψ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n)) ∧
      (∀ n, HasCompactSupport (ψ n)) ∧
      Tendsto
        (fun n => eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal p) volume)
        atTop (nhds 0) ∧
      (∀ i : Fin d,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) -
                Ω.indicator (fun y => hw.weakGrad y i) x)
              (ENNReal.ofReal p) volume)
          atTop (nhds 0)) := by sorry
