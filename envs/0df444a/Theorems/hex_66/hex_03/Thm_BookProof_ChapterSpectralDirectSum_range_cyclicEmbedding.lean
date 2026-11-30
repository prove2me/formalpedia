-- Prove2me | Theorems.hex_66.hex_03.Thm_BookProof_ChapterSpectralDirectSum_range_cyclicEmbedding
-- name    : BookProof.ChapterSpectralDirectSum.range_cyclicEmbedding
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T02:14:51.946077+00:00
-- url     : https://prove2.me/theorems/66031210-6d79-4a76-bbac-2b6efbe73a9d
-- title:
--   `BookProof.ChapterSpectralDirectSum.range_cyclicEmbedding` : LinearMap.range (cyclicEmbedding T hT xi).toLinearMap = cyclicSubspace T hT xi
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSpectralDirectSum`.
--
--   `BookProof.ChapterSpectralDirectSum.range_cyclicEmbedding` : LinearMap.range (cyclicEmbedding T hT xi).toLinearMap = cyclicSubspace T hT xi
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterSpectralDirectSum.range_cyclicEmbedding`.

-- Generated from ChapterSpectralDirectSum.lean — theorem BookProof.ChapterSpectralDirectSum.range_cyclicEmbedding
import Definitions.hex_fe.hex_56.Def_ChapterAbelianGelfandModel
import Definitions.hex_88.hex_1b.Def_ChapterSpectralMultiplication
import Definitions.hex_59.hex_78.Def_ChapterCyclicDecomposition
import Definitions.hex_12.hex_00.Def_ChapterCyclicDirectSum
import Mathlib
import Definitions.hex_ee.hex_6e.Def_ChapterSpectralDirectSum
open BookProof.ChapterSpectralDirectSum


noncomputable section

open MeasureTheory Complex


open BookProof.ChapterAbelianGelfandModel BookProof.ChapterSpectralMultiplication
open BookProof.ChapterCyclicDecomposition BookProof.ChapterCyclicDirectSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →L[ℂ] H) (hT : IsStarNormal T) (xi : H)

theorem BookProof.ChapterSpectralDirectSum.range_cyclicEmbedding :
    LinearMap.range (cyclicEmbedding T hT xi).toLinearMap = cyclicSubspace T hT xi := by sorry
