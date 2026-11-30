-- Prove2me | Theorems.hex_a2.hex_4f.Thm_BookProof_ChapterSolidHarmonic_radialFactor_euler
-- name    : BookProof.ChapterSolidHarmonic.radialFactor_euler
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T23:17:22.051868+00:00
-- url     : https://prove2.me/theorems/a24fc47b-d4a3-494d-9ecb-330bfd620d4d
-- title:
--   `BookProof.ChapterSolidHarmonic.radialFactor_euler` (e : E) (l μ : ℕ) (x : E) : fderiv ℝ (radialFactor e l μ) x x = ((l - μ : ℕ) : ℝ) * radialFactor e l μ x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSolidHarmonic`.
--
--   `BookProof.ChapterSolidHarmonic.radialFactor_euler` (e : E) (l μ : ℕ) (x : E) : fderiv ℝ (radialFactor e l μ) x x = ((l - μ : ℕ) : ℝ) * radialFactor e l μ x
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterSolidHarmonic.radialFactor_euler`.

-- Generated from ChapterSolidHarmonic.lean — theorem BookProof.ChapterSolidHarmonic.radialFactor_euler
import Definitions.hex_25.hex_b8.Def_ChapterLaplacianProduct
import Definitions.hex_99.hex_1d.Def_ChapterSolidHarmonicTools
import Mathlib
import Definitions.hex_71.hex_b7.Def_ChapterSolidHarmonic
import Definitions.hex_43.hex_db.Def_ChapterLegendrePolynomial
import Definitions.hex_ac.hex_20.Def_ChapterRadialLaplacian
open BookProof.ChapterLegendrePolynomial
open BookProof.ChapterRadialLaplacian
open BookProof.ChapterSolidHarmonic



open Laplacian InnerProductSpace Polynomial
open BookProof.ChapterRadialLaplacian BookProof.ChapterLaplacianProduct
open BookProof.ChapterSolidHarmonicTools BookProof.ChapterLegendrePolynomial
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem BookProof.ChapterSolidHarmonic.radialFactor_euler (e : E) (l μ : ℕ) (x : E) :
    fderiv ℝ (radialFactor e l μ) x x = ((l - μ : ℕ) : ℝ) * radialFactor e l μ x := by sorry
