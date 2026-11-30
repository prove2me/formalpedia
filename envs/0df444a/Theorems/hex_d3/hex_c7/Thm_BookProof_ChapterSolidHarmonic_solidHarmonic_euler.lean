-- Prove2me | Theorems.hex_d3.hex_c7.Thm_BookProof_ChapterSolidHarmonic_solidHarmonic_euler
-- name    : BookProof.ChapterSolidHarmonic.solidHarmonic_euler
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T14:54:23.488161+00:00
-- url     : https://prove2.me/theorems/d3c7a4d9-29c4-41ea-87d2-4a3ea0ad007a
-- title:
--   `BookProof.ChapterSolidHarmonic.solidHarmonic_euler` (u v e : E) {l μ : ℕ} (hμ : μ ≤ l) (x : E) : fderiv ℝ (solidHarmonic u v e l μ) x x = (l : ℝ) * solidHarmonic u v e l μ x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSolidHarmonic`.
--
--   `BookProof.ChapterSolidHarmonic.solidHarmonic_euler` (u v e : E) {l μ : ℕ} (hμ : μ ≤ l) (x : E) : fderiv ℝ (solidHarmonic u v e l μ) x x = (l : ℝ) * solidHarmonic u v e l μ x
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterSolidHarmonic.solidHarmonic_euler`.

-- Generated from ChapterSolidHarmonic.lean — theorem BookProof.ChapterSolidHarmonic.solidHarmonic_euler
import Definitions.hex_ac.hex_20.Def_ChapterRadialLaplacian
import Definitions.hex_25.hex_b8.Def_ChapterLaplacianProduct
import Definitions.hex_99.hex_1d.Def_ChapterSolidHarmonicTools
import Definitions.hex_43.hex_db.Def_ChapterLegendrePolynomial
import Mathlib
import Definitions.hex_71.hex_b7.Def_ChapterSolidHarmonic
open BookProof.ChapterSolidHarmonic



open Laplacian InnerProductSpace Polynomial
open BookProof.ChapterRadialLaplacian BookProof.ChapterLaplacianProduct
open BookProof.ChapterSolidHarmonicTools BookProof.ChapterLegendrePolynomial
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem BookProof.ChapterSolidHarmonic.solidHarmonic_euler (u v e : E) {l μ : ℕ} (hμ : μ ≤ l) (x : E) :
    fderiv ℝ (solidHarmonic u v e l μ) x x = (l : ℝ) * solidHarmonic u v e l μ x := by sorry
