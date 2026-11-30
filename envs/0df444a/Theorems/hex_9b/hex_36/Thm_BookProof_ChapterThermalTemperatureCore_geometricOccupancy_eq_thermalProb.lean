-- Prove2me | Theorems.hex_9b.hex_36.Thm_BookProof_ChapterThermalTemperatureCore_geometricOccupancy_eq_thermalProb
-- name    : BookProof.ChapterThermalTemperatureCore.geometricOccupancy_eq_thermalProb
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T16:06:32.304076+00:00
-- url     : https://prove2.me/theorems/9b367f05-6292-4a54-96a9-6578f748fb82
-- title:
--   `BookProof.ChapterThermalTemperatureCore.geometricOccupancy_eq_thermalProb` (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) : geometricOccupancy r n = thermalProb (geometricMean r) n
-- statement:
--   Prove the following Lean 4 theorem from `ChapterThermalTemperatureCore`.
--
--   `BookProof.ChapterThermalTemperatureCore.geometricOccupancy_eq_thermalProb` (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) : geometricOccupancy r n = thermalProb (geometricMean r) n
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterThermalTemperatureCore.geometricOccupancy_eq_thermalProb`.

-- Generated from ChapterThermalTemperatureCore.lean — theorem BookProof.ChapterThermalTemperatureCore.geometricOccupancy_eq_thermalProb
import Definitions.hex_22.hex_36.Def_ChapterCoherentOccupation
import Definitions.hex_ce.hex_d4.Def_ChapterBoseEinstein
import Mathlib
import Definitions.hex_80.hex_2c.Def_ChapterThermalTemperatureCore
import Definitions.hex_4a.hex_08.Def_ChapterCoherentTemperature
open BookProof.ChapterCoherentTemperature
open BookProof.ChapterThermalTemperatureCore


noncomputable section


open BookProof.ChapterCoherentTemperature BookProof.ChapterCoherentOccupation
open BookProof.ChapterBoseEinstein

variable {r : ℝ}

theorem BookProof.ChapterThermalTemperatureCore.geometricOccupancy_eq_thermalProb (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) :
    geometricOccupancy r n = thermalProb (geometricMean r) n := by sorry
