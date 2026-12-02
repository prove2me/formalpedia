-- Prove2me | Theorems.hex_d6.hex_d4.Thm_DeGiorgi_exists_smooth_W1p_approx_of_supportedWitness
-- name    : DeGiorgi.exists_smooth_W1p_approx_of_supportedWitness
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:43:30.463782+00:00
-- url     : https://prove2.me/theorems/d6d45958-224b-550a-8a81-2563faf85196
-- title:
--   De Giorgi: exists smooth W1p approx of supported Witness
-- statement:
--   The De Giorgi construction uses the exists smooth W1p approx of supported Witness property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/Approximation.lean#L1238-L1439
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/Approximation.lean#L1238-L1439

import Definitions.hex_e0.hex_bd.Def_DeGiorgi_SobolevSpace_Witnesses
import Definitions.hex_be.hex_8a.Def_DeGiorgi_SobolevSpace_Approximation
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
set_option maxHeartbeats 1000000

theorem DeGiorgi.exists_smooth_W1p_approx_of_supportedWitness
    {Ω K : Set E} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p)
    {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u Ω)
    (hK_compact : IsCompact K) (hKΩ : K ⊆ Ω)
    (hu_sub : tsupport u ⊆ K)
    (hgrad_sub : ∀ i : Fin d, tsupport (fun x => hw.weakGrad x i) ⊆ K) :
    ∃ φ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      (∀ n, HasCompactSupport (φ n)) ∧
      (∀ n, tsupport (φ n) ⊆ Ω) ∧
      Tendsto
        (fun n => eLpNorm (fun x => φ n x - u x) (ENNReal.ofReal p) (volume.restrict Ω))
        atTop (nhds 0) ∧
      (∀ i : Fin d,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
              (ENNReal.ofReal p) (volume.restrict Ω))
          atTop (nhds 0)) := by sorry
