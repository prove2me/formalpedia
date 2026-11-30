-- Prove2me | Theorems.hex_b3.hex_6c.Thm_BookProof_ChapterCoherentThermalFidelity_fidelityC_width
-- name    : BookProof.ChapterCoherentThermalFidelity.fidelityC_width
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T22:12:59.58124+00:00
-- url     : https://prove2.me/theorems/b36cce68-fdad-4381-8e10-e41bb41ba87a
-- title:
--   `BookProof.ChapterCoherentThermalFidelity.fidelityC_width` {n : ℕ} (q k : EuclideanSpace ℂ (Fin n)) : fidelityC q k = Real.exp (-(‖q - k‖ ^ 2 / (coherentWidth + coherentWidth)))
-- statement:
--   Prove the following Lean 4 theorem from `ChapterCoherentThermalFidelity`.
--
--   `BookProof.ChapterCoherentThermalFidelity.fidelityC_width` {n : ℕ} (q k : EuclideanSpace ℂ (Fin n)) : fidelityC q k = Real.exp (-(‖q - k‖ ^ 2 / (coherentWidth + coherentWidth)))
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterCoherentThermalFidelity.fidelityC_width`.

-- Generated from ChapterCoherentThermalFidelity.lean — theorem BookProof.ChapterCoherentThermalFidelity.fidelityC_width
import Definitions.hex_22.hex_36.Def_ChapterCoherentOccupation
import Definitions.hex_4a.hex_08.Def_ChapterCoherentTemperature
import Definitions.hex_f7.hex_5a.Def_ChapterCoherentFidelity
import Definitions.hex_85.hex_58.Def_ChapterDisplacedThermalOverlap
import Mathlib
import Definitions.hex_3d.hex_9b.Def_ChapterCoherentThermalFidelity
open BookProof.ChapterCoherentThermalFidelity


noncomputable section


open BookProof.ChapterCoherentOccupation BookProof.ChapterCoherentTemperature
open BookProof.ChapterCoherentFidelity BookProof.ChapterDisplacedThermalOverlap
open Real

variable {nbar lam : ℝ}

theorem BookProof.ChapterCoherentThermalFidelity.fidelityC_width {n : ℕ} (q k : EuclideanSpace ℂ (Fin n)) :
    fidelityC q k = Real.exp (-(‖q - k‖ ^ 2 / (coherentWidth + coherentWidth))) := by sorry
