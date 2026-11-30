-- Prove2me | Theorems.hex_53.hex_a4.Thm_BookProof_ChapterThermalTemperatureCore_geometricOccupancy_variance
-- name    : BookProof.ChapterThermalTemperatureCore.geometricOccupancy_variance
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T16:24:33.519684+00:00
-- url     : https://prove2.me/theorems/53a4620a-db8b-4666-8bbf-9e75d98793a9
-- title:
--   `BookProof.ChapterThermalTemperatureCore.geometricOccupancy_variance` (h0 : 0 ≤ r) (h1 : r < 1) : (∑' n : ℕ, (n : ℝ) ^ 2 * geometricOccupancy r n) - (∑' n : ℕ, (n : ℝ) * geometricO
-- statement:
--   Prove the following Lean 4 theorem from `ChapterThermalTemperatureCore`.
--
--   `BookProof.ChapterThermalTemperatureCore.geometricOccupancy_variance` (h0 : 0 ≤ r) (h1 : r < 1) : (∑' n : ℕ, (n : ℝ) ^ 2 * geometricOccupancy r n) - (∑' n : ℕ, (n : ℝ) * geometricOccupancy r n) ^ 2 = r / (1 - r) ^ 2
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterThermalTemperatureCore.geometricOccupancy_variance`.

-- Generated from ChapterThermalTemperatureCore.lean — theorem BookProof.ChapterThermalTemperatureCore.geometricOccupancy_variance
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

theorem BookProof.ChapterThermalTemperatureCore.geometricOccupancy_variance (h0 : 0 ≤ r) (h1 : r < 1) :
    (∑' n : ℕ, (n : ℝ) ^ 2 * geometricOccupancy r n)
      - (∑' n : ℕ, (n : ℝ) * geometricOccupancy r n) ^ 2 = r / (1 - r) ^ 2 := by sorry
