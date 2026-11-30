-- Prove2me | Theorems.hex_cd.hex_32.Thm_BookProof_ChapterSolidHarmonic_solidHarmonicIm_euler
-- name    : BookProof.ChapterSolidHarmonic.solidHarmonicIm_euler
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T14:56:51.860167+00:00
-- url     : https://prove2.me/theorems/cd32321b-012c-40bf-b6fb-bdf13bf00b67
-- title:
--   `BookProof.ChapterSolidHarmonic.solidHarmonicIm_euler` (u v e : E) {l μ : ℕ} (hμ : μ ≤ l) (x : E) : fderiv ℝ (solidHarmonicIm u v e l μ) x x = (l : ℝ) * solidHarmonicIm u v e l μ x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSolidHarmonic`.
--
--   `BookProof.ChapterSolidHarmonic.solidHarmonicIm_euler` (u v e : E) {l μ : ℕ} (hμ : μ ≤ l) (x : E) : fderiv ℝ (solidHarmonicIm u v e l μ) x x = (l : ℝ) * solidHarmonicIm u v e l μ x
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterSolidHarmonic.solidHarmonicIm_euler`.

-- Generated from ChapterSolidHarmonic.lean — theorem BookProof.ChapterSolidHarmonic.solidHarmonicIm_euler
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

theorem BookProof.ChapterSolidHarmonic.solidHarmonicIm_euler (u v e : E) {l μ : ℕ} (hμ : μ ≤ l) (x : E) :
    fderiv ℝ (solidHarmonicIm u v e l μ) x x = (l : ℝ) * solidHarmonicIm u v e l μ x := by sorry
