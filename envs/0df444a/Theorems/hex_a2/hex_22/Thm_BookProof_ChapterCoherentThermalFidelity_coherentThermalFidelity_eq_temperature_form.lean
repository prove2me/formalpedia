-- Prove2me | Theorems.hex_a2.hex_22.Thm_BookProof_ChapterCoherentThermalFidelity_coherentThermalFidelity_eq_temperature_form
-- name    : BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity_eq_temperature_form
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T22:13:23.045097+00:00
-- url     : https://prove2.me/theorems/a222d5f4-323d-43ff-a082-e64ebb1ddf02
-- title:
--   `BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity_eq_temperature_form` (h : 0 ≤ nbar) (lam : ℝ) : coherentThermalFidelity nbar lam = Real.exp (-(lam / (thermalTempe
-- statement:
--   Prove the following Lean 4 theorem from `ChapterCoherentThermalFidelity`.
--
--   `BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity_eq_temperature_form` (h : 0 ≤ nbar) (lam : ℝ) : coherentThermalFidelity nbar lam = Real.exp (-(lam / (thermalTemperature nbar + coherentWidth))) / (thermalTemperature nbar + coherentWidth)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity_eq_temperature_form`.

-- Generated from ChapterCoherentThermalFidelity.lean — theorem BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity_eq_temperature_form
import Definitions.hex_22.hex_36.Def_ChapterCoherentOccupation
import Definitions.hex_f7.hex_5a.Def_ChapterCoherentFidelity
import Definitions.hex_85.hex_58.Def_ChapterDisplacedThermalOverlap
import Mathlib
import Definitions.hex_3d.hex_9b.Def_ChapterCoherentThermalFidelity
import Definitions.hex_4a.hex_08.Def_ChapterCoherentTemperature
open BookProof.ChapterCoherentTemperature
open BookProof.ChapterCoherentThermalFidelity


noncomputable section


open BookProof.ChapterCoherentOccupation BookProof.ChapterCoherentTemperature
open BookProof.ChapterCoherentFidelity BookProof.ChapterDisplacedThermalOverlap
open Real

variable {nbar lam : ℝ}

theorem BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity_eq_temperature_form (h : 0 ≤ nbar) (lam : ℝ) :
    coherentThermalFidelity nbar lam
      = Real.exp (-(lam / (thermalTemperature nbar + coherentWidth)))
        / (thermalTemperature nbar + coherentWidth) := by sorry
