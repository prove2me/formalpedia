-- Prove2me | Theorems.hex_c0.hex_79.Thm_BookProof_ChapterCoherentThermalFidelity_dtOverlap_width_eq_two_tau
-- name    : BookProof.ChapterCoherentThermalFidelity.dtOverlap_width_eq_two_tau
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T22:14:13.63291+00:00
-- url     : https://prove2.me/theorems/c079c44c-19ea-4752-b404-27cf729926fb
-- title:
--   `BookProof.ChapterCoherentThermalFidelity.dtOverlap_width_eq_two_tau` (nb : NNReal) : ((nb : ℝ) + 1 / 2) + ((nb : ℝ) + 1 / 2) = thermalTemperature (nb : ℝ) + thermalTemperature (nb
-- statement:
--   Prove the following Lean 4 theorem from `ChapterCoherentThermalFidelity`.
--
--   `BookProof.ChapterCoherentThermalFidelity.dtOverlap_width_eq_two_tau` (nb : NNReal) : ((nb : ℝ) + 1 / 2) + ((nb : ℝ) + 1 / 2) = thermalTemperature (nb : ℝ) + thermalTemperature (nb : ℝ)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterCoherentThermalFidelity.dtOverlap_width_eq_two_tau`.

-- Generated from ChapterCoherentThermalFidelity.lean — theorem BookProof.ChapterCoherentThermalFidelity.dtOverlap_width_eq_two_tau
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

theorem BookProof.ChapterCoherentThermalFidelity.dtOverlap_width_eq_two_tau (nb : NNReal) :
    ((nb : ℝ) + 1 / 2) + ((nb : ℝ) + 1 / 2)
      = thermalTemperature (nb : ℝ) + thermalTemperature (nb : ℝ) := by sorry
