-- Prove2me | Theorems.hex_c0.hex_15.Thm_BookProof_ChapterSpectralDirectSum_orthogonalFamily_cyclicEmbedding
-- name    : BookProof.ChapterSpectralDirectSum.orthogonalFamily_cyclicEmbedding
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T02:15:30.468486+00:00
-- url     : https://prove2.me/theorems/c0151cb2-c140-4ec2-9400-b3b49c9554bd
-- title:
--   `BookProof.ChapterSpectralDirectSum.orthogonalFamily_cyclicEmbedding` {S : Set H} (hS : OrthogonalCyclicFamily T hT S) : OrthogonalFamily ℂ (fun x : S => Lp ℂ 2 (spectralMeasure T
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSpectralDirectSum`.
--
--   `BookProof.ChapterSpectralDirectSum.orthogonalFamily_cyclicEmbedding` {S : Set H} (hS : OrthogonalCyclicFamily T hT S) : OrthogonalFamily ℂ (fun x : S => Lp ℂ 2 (spectralMeasure T hT (x : H))) (fun x : S => cyclicEmbedding T hT (x : H))
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterSpectralDirectSum.orthogonalFamily_cyclicEmbedding`.

-- Generated from ChapterSpectralDirectSum.lean — theorem BookProof.ChapterSpectralDirectSum.orthogonalFamily_cyclicEmbedding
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

theorem BookProof.ChapterSpectralDirectSum.orthogonalFamily_cyclicEmbedding {S : Set H} (hS : OrthogonalCyclicFamily T hT S) :
    OrthogonalFamily ℂ (fun x : S => Lp ℂ 2 (spectralMeasure T hT (x : H)))
      (fun x : S => cyclicEmbedding T hT (x : H)) := by sorry
