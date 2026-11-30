-- Prove2me | Theorems.hex_9f.hex_3d.Thm_BookProof_ChapterEnergyBoundedEvolution_eLpNorm_evol
-- name    : BookProof.ChapterEnergyBoundedEvolution.eLpNorm_evol
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-08T02:47:25.647309+00:00
-- url     : https://prove2.me/theorems/9f3dfbad-95c2-457e-bdcb-7666e6b4b430
-- title:
--   `BookProof.ChapterEnergyBoundedEvolution.eLpNorm_evol` (t : ℝ) (f : X → ℂ) (p : ℝ≥0∞) : eLpNorm (evol E t f) p μ = eLpNorm f p μ
-- statement:
--   Prove the following Lean 4 theorem from `ChapterEnergyBoundedEvolution`.
--
--   `BookProof.ChapterEnergyBoundedEvolution.eLpNorm_evol` (t : ℝ) (f : X → ℂ) (p : ℝ≥0∞) : eLpNorm (evol E t f) p μ = eLpNorm f p μ
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterEnergyBoundedEvolution.eLpNorm_evol`.

-- Generated from ChapterEnergyBoundedEvolution.lean — theorem BookProof.ChapterEnergyBoundedEvolution.eLpNorm_evol
import Definitions.hex_7b.hex_16.Def_ChapterEnergyBandDecomposition
import Mathlib
import Definitions.hex_ed.hex_21.Def_ChapterEnergyBoundedEvolution
open BookProof.ChapterEnergyBoundedEvolution



open MeasureTheory Complex
open scoped ENNReal
open BookProof.EnergyBandDecomposition

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {E : X → ℝ} {f : X → ℂ}

theorem BookProof.ChapterEnergyBoundedEvolution.eLpNorm_evol (t : ℝ) (f : X → ℂ) (p : ℝ≥0∞) :
    eLpNorm (evol E t f) p μ = eLpNorm f p μ := by sorry
