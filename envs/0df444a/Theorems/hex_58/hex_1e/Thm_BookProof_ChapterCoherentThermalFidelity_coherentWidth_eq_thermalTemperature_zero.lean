-- Prove2me | Theorems.hex_58.hex_1e.Thm_BookProof_ChapterCoherentThermalFidelity_coherentWidth_eq_thermalTemperature_zero
-- name    : BookProof.ChapterCoherentThermalFidelity.coherentWidth_eq_thermalTemperature_zero
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T22:12:40.701975+00:00
-- url     : https://prove2.me/theorems/581e2fec-bc7f-4efb-8184-f01effee4ec7
-- title:
--   `BookProof.ChapterCoherentThermalFidelity.coherentWidth_eq_thermalTemperature_zero` : coherentWidth = thermalTemperature 0
-- statement:
--   Prove the following Lean 4 theorem from `ChapterCoherentThermalFidelity`.
--
--   `BookProof.ChapterCoherentThermalFidelity.coherentWidth_eq_thermalTemperature_zero` : coherentWidth = thermalTemperature 0
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterCoherentThermalFidelity.coherentWidth_eq_thermalTemperature_zero`.

-- Generated from ChapterCoherentThermalFidelity.lean — theorem BookProof.ChapterCoherentThermalFidelity.coherentWidth_eq_thermalTemperature_zero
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

theorem BookProof.ChapterCoherentThermalFidelity.coherentWidth_eq_thermalTemperature_zero :
    coherentWidth = thermalTemperature 0 := by sorry
