-- Prove2me | Theorems.hex_9f.hex_87.Thm_BookProof_ChapterCoherentThermalFidelity_coherentThermalFidelity_width_eq
-- name    : BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity_width_eq
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T22:13:18.639986+00:00
-- url     : https://prove2.me/theorems/9f8708f7-c480-401b-a05d-ed22c3b09241
-- title:
--   `BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity_width_eq` (nbar : ℝ) : nbar + 1 = thermalTemperature nbar + coherentWidth
-- statement:
--   Prove the following Lean 4 theorem from `ChapterCoherentThermalFidelity`.
--
--   `BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity_width_eq` (nbar : ℝ) : nbar + 1 = thermalTemperature nbar + coherentWidth
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity_width_eq`.

-- Generated from ChapterCoherentThermalFidelity.lean — theorem BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity_width_eq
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

theorem BookProof.ChapterCoherentThermalFidelity.coherentThermalFidelity_width_eq (nbar : ℝ) :
    nbar + 1 = thermalTemperature nbar + coherentWidth := by sorry
