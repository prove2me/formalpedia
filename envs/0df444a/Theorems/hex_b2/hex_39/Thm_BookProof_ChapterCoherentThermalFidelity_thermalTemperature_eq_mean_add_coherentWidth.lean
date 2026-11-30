-- Prove2me | Theorems.hex_b2.hex_39.Thm_BookProof_ChapterCoherentThermalFidelity_thermalTemperature_eq_mean_add_coherentWidth
-- name    : BookProof.ChapterCoherentThermalFidelity.thermalTemperature_eq_mean_add_coherentWidth
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T22:16:07.161163+00:00
-- url     : https://prove2.me/theorems/b2390154-e3ee-4101-8ede-9eea6754ecc4
-- title:
--   `BookProof.ChapterCoherentThermalFidelity.thermalTemperature_eq_mean_add_coherentWidth` (nbar : ℝ) : thermalTemperature nbar = nbar + coherentWidth
-- statement:
--   Prove the following Lean 4 theorem from `ChapterCoherentThermalFidelity`.
--
--   `BookProof.ChapterCoherentThermalFidelity.thermalTemperature_eq_mean_add_coherentWidth` (nbar : ℝ) : thermalTemperature nbar = nbar + coherentWidth
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterCoherentThermalFidelity.thermalTemperature_eq_mean_add_coherentWidth`.

-- Generated from ChapterCoherentThermalFidelity.lean — theorem BookProof.ChapterCoherentThermalFidelity.thermalTemperature_eq_mean_add_coherentWidth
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

theorem BookProof.ChapterCoherentThermalFidelity.thermalTemperature_eq_mean_add_coherentWidth (nbar : ℝ) :
    thermalTemperature nbar = nbar + coherentWidth := by sorry
