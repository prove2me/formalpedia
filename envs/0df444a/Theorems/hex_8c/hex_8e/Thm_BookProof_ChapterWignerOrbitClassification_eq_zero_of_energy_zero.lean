-- Prove2me | Theorems.hex_8c.hex_8e.Thm_BookProof_ChapterWignerOrbitClassification_eq_zero_of_energy_zero
-- name    : BookProof.ChapterWignerOrbitClassification.eq_zero_of_energy_zero
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T18:17:57.250184+00:00
-- url     : https://prove2.me/theorems/8c8eca65-0b31-4e12-942a-9a303bf57e7c
-- title:
--   `BookProof.ChapterWignerOrbitClassification.eq_zero_of_energy_zero` {p : Fin 4 → ℝ} (hmass : 0 ≤ minkSq p) (h0 : p 0 = 0) : ∀ i, p i = 0
-- statement:
--   Prove the following Lean 4 theorem from `ChapterWignerOrbitClassification`.
--
--   `BookProof.ChapterWignerOrbitClassification.eq_zero_of_energy_zero` {p : Fin 4 → ℝ} (hmass : 0 ≤ minkSq p) (h0 : p 0 = 0) : ∀ i, p i = 0
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterWignerOrbitClassification.eq_zero_of_energy_zero`.

-- Generated from ChapterWignerOrbitClassification.lean — theorem BookProof.ChapterWignerOrbitClassification.eq_zero_of_energy_zero
import Definitions.hex_45.hex_38.Def_ChapterWignerLittleGroup
import Definitions.hex_41.hex_20.Def_ChapterWignerLittleGroupOrbits
import Mathlib
import Definitions.hex_35.hex_54.Def_ChapterWignerOrbitClassification
import Definitions.hex_2d.hex_94.Def_ChapterGravityProjector
open BookProof.ChapterGravityProjector
open BookProof.ChapterWignerOrbitClassification


open Matrix Complex


open BookProof.ChapterWignerLittleGroup BookProof.ChapterWignerLittleGroupOrbits

theorem BookProof.ChapterWignerOrbitClassification.eq_zero_of_energy_zero {p : Fin 4 → ℝ} (hmass : 0 ≤ minkSq p) (h0 : p 0 = 0) :
    ∀ i, p i = 0 := by sorry
