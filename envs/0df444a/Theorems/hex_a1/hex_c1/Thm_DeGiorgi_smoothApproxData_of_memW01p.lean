-- Prove2me | Theorems.hex_a1.hex_c1.Thm_DeGiorgi_smoothApproxData_of_memW01p
-- name    : DeGiorgi.smoothApproxData_of_memW01p
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:02:12.005062+00:00
-- url     : https://prove2.me/theorems/a1c19b50-49c6-52a7-b325-c37e44d24ae3
-- title:
--   De Giorgi: smooth Approx Data of mem W01p
-- statement:
--   The De Giorgi construction uses the smooth Approx Data of mem W01p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/PositivePart.lean#L196-L210
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/PositivePart.lean#L196-L210

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_86.hex_a7.Def_DeGiorgi_StampacchiaTruncation
import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]

theorem DeGiorgi.smoothApproxData_of_memW01p
    {Ω : Set E} {u : E → ℝ}
    (hu : MemW01p 2 u Ω) :
    ∃ (hw : MemW1pWitness 2 u Ω) (φ : ℕ → E → ℝ),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      (∀ n, HasCompactSupport (φ n)) ∧
      (∀ n, tsupport (φ n) ⊆ Ω) ∧
      Tendsto (fun n => eLpNorm (fun x => φ n x - u x) 2 (volume.restrict Ω))
        atTop (nhds 0) ∧
      ∀ i : Fin d,
        Tendsto (fun n => eLpNorm
          (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
          2 (volume.restrict Ω))
          atTop (nhds 0) := by sorry
