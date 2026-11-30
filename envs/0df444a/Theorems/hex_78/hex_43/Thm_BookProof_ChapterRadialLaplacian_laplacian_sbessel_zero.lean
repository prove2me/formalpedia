-- Prove2me | Theorems.hex_78.hex_43.Thm_BookProof_ChapterRadialLaplacian_laplacian_sbessel_zero
-- name    : BookProof.ChapterRadialLaplacian.laplacian_sbessel_zero
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T19:46:44.587698+00:00
-- url     : https://prove2.me/theorems/784330ee-3e0e-4b2f-bde7-21aef7433f23
-- title:
--   `BookProof.ChapterRadialLaplacian.laplacian_sbessel_zero` [FiniteDimensional ℝ E] (h3 : Module.finrank ℝ E = 3) {p : ℝ} {x : E} (hp : p ≠ 0) (hx : x ≠ 0) : (Δ fun y : E => sbessel
-- statement:
--   Prove the following Lean 4 theorem from `ChapterRadialLaplacian`.
--
--   `BookProof.ChapterRadialLaplacian.laplacian_sbessel_zero` [FiniteDimensional ℝ E] (h3 : Module.finrank ℝ E = 3) {p : ℝ} {x : E} (hp : p ≠ 0) (hx : x ≠ 0) : (Δ fun y : E => sbessel 0 (p * ‖y‖)) x = -(p ^ 2) * sbessel 0 (p * ‖x‖)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterRadialLaplacian.laplacian_sbessel_zero`.

-- Generated from ChapterRadialLaplacian.lean — theorem BookProof.ChapterRadialLaplacian.laplacian_sbessel_zero
import Mathlib
import Definitions.hex_ac.hex_20.Def_ChapterRadialLaplacian
import Definitions.hex_94.hex_4b.Def_ChapterSphericalBessel
open BookProof.ChapterSphericalBessel
open BookProof.ChapterRadialLaplacian



open Filter Laplacian InnerProductSpace
open scoped InnerProductSpace RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem BookProof.ChapterRadialLaplacian.laplacian_sbessel_zero [FiniteDimensional ℝ E] (h3 : Module.finrank ℝ E = 3)
    {p : ℝ} {x : E} (hp : p ≠ 0) (hx : x ≠ 0) :
    (Δ fun y : E => sbessel 0 (p * ‖y‖)) x = -(p ^ 2) * sbessel 0 (p * ‖x‖) := by sorry
