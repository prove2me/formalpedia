-- Prove2me | Theorems.hex_a2.hex_3c.Thm_BookProof_ChapterH8_sirk_band_refinement_of_orthonormal
-- name    : BookProof.ChapterH8.sirk_band_refinement_of_orthonormal
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T17:52:47.323183+00:00
-- url     : https://prove2.me/theorems/a23c992f-e207-4f78-8902-547bb7af95ee
-- title:
--   The Lean 4 theorem `sirk_band_refinement_of_orthonormal` in the `ChapterH8Bases` chapter of the timepiece formalization
-- statement:
--   The Lean 4 theorem `sirk_band_refinement_of_orthonormal` in the `ChapterH8Bases` chapter of the timepiece formalization.
-- source:
--   https://github.com/leonardopedro/timepiece/blob/61595bc/BookProof/ChapterH8Bases.lean

-- Generated from ChapterH8Bases.lean — theorem BookProof.ChapterH8.sirk_band_refinement_of_orthonormal
import Definitions.hex_f7.hex_12.Def_ChapterH5
import Definitions.hex_48.hex_aa.Def_ChapterH6
import Mathlib
import Definitions.hex_a6.hex_c0.Def_ChapterH8Bases
import Definitions.hex_99.hex_7d.Def_ChapterH4
import Definitions.hex_70.hex_ed.Def_ChapterH8
open BookProof.ChapterH4
open BookProof.ChapterH8


noncomputable section


open BookProof.ChapterH4 BookProof.ChapterH5 BookProof.ChapterH6



variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open ContinuousLinearMap

theorem BookProof.ChapterH8.sirk_band_refinement_of_orthonormal {m n : ℕ} (hmn : m ≤ n) (X : E →L[ℂ] E)
    (w : Fin m → E) (w' : Fin n → E) (hw : Orthonormal ℂ w) (hw' : Orthonormal ℂ w')
    (hnest : ∀ i : Fin m, w i = w' (Fin.castLE hmn i))
    (hinvm : ∀ x, ∃ y, X (orthonormalEmbedding w hw x) = orthonormalEmbedding w hw y)
    (hinvn : ∀ x, ∃ y, X (orthonormalEmbedding w' hw' x) = orthonormalEmbedding w' hw' y)
    (p : Polynomial ℂ) (v : E)
    (hv : orthonormalEmbedding w hw ((adjoint (orthonormalEmbedding w hw)) v) = v) :
    orthonormalEmbedding w' hw'
        ((Polynomial.aeval (compress (orthonormalEmbedding w' hw') X) p)
          ((adjoint (orthonormalEmbedding w' hw')) v))
      = orthonormalEmbedding w hw
        ((Polynomial.aeval (compress (orthonormalEmbedding w hw) X) p)
          ((adjoint (orthonormalEmbedding w hw)) v)) := by sorry
