-- Prove2me | Theorems.hex_9a.hex_87.Thm_BookProof_ChapterSeparableL2Model_measurable_coordMap
-- name    : BookProof.ChapterSeparableL2Model.measurable_coordMap
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T02:33:50.076378+00:00
-- url     : https://prove2.me/theorems/9a87746f-d098-436d-9cce-f92ad8eedec4
-- title:
--   `BookProof.ChapterSeparableL2Model.measurable_coordMap` : Measurable (coordMap D)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSeparableL2Model`.
--
--   `BookProof.ChapterSeparableL2Model.measurable_coordMap` : Measurable (coordMap D)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterSeparableL2Model.measurable_coordMap`.

-- Generated from ChapterSeparableL2Model.lean — theorem BookProof.ChapterSeparableL2Model.measurable_coordMap
import Definitions.hex_fe.hex_56.Def_ChapterAbelianGelfandModel
import Definitions.hex_87.hex_f3.Def_ChapterAbelianCyclicModel
import Definitions.hex_e7.hex_00.Def_ChapterAbelianDirectSum
import Definitions.hex_8c.hex_4d.Def_ChapterLinftyMultiplication
import Definitions.hex_ca.hex_38.Def_ChapterStandardBorelClassification
import Mathlib
import Definitions.hex_f7.hex_30.Def_ChapterSeparableL2Model
import Definitions.hex_95.hex_dc.Def_ChapterWignerSymmetry
open BookProof.ChapterWignerSymmetry
open BookProof.ChapterSeparableL2Model


noncomputable section

open MeasureTheory TopologicalSpace


open BookProof.ChapterAbelianGelfandModel BookProof.ChapterAbelianCyclicModel
open BookProof.ChapterAbelianDirectSum BookProof.ChapterLinftyMultiplication
open BookProof.ChapterStandardBorelClassification

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
  [BorelSpace Y] (mu : Measure Y) [IsFiniteMeasure mu] [mu.WeaklyRegular]
variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] (D : Set C(Y, ℂ)) [Countable D]

theorem BookProof.ChapterSeparableL2Model.measurable_coordMap : Measurable (coordMap D) := by sorry
