-- Prove2me | Theorems.hex_51.hex_91.Thm_BookProof_UnboundedSpectralModel_mulRep_cayleyFn_eq_zero_inc
-- name    : BookProof.UnboundedSpectralModel.mulRep_cayleyFn_eq_zero_inc
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-21T13:59:58.380278+00:00
-- url     : https://prove2.me/theorems/51918e95-7a4f-47e5-9130-f07599f0d0ba
-- title:
--   `BookProof.UnboundedSpectralModel.mulRep_cayleyFn_eq_zero_inc` [IsFiniteMeasure mu] : mulRep mu (cayleyFn T) = 0
-- statement:
--   Prove the following Lean 4 theorem from `ChapterUnboundedSpectralModel`.
--
--   `BookProof.UnboundedSpectralModel.mulRep_cayleyFn_eq_zero_inc` [IsFiniteMeasure mu] : mulRep mu (cayleyFn T) = 0
--
--   Formalization note: Lean 4 identifier `BookProof.UnboundedSpectralModel.mulRep_cayleyFn_eq_zero_inc`.
--
--   Replaces the unuploadable node `BookProof_UnboundedSpectralModel_mulRep_cayleyFn_eq_zero`, whose statement name is already declared inside its published definition bundle; the `_inc` suffix publishes the same statement as its own node.

-- Generated from ChapterUnboundedSpectralModel.lean — theorem BookProof.UnboundedSpectralModel.mulRep_cayleyFn_eq_zero_inc
import Definitions.hex_4e.hex_42.Def_ChapterUnitaryTransport
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_fe.hex_56.Def_ChapterAbelianGelfandModel
import Definitions.hex_88.hex_1b.Def_ChapterSpectralMultiplication
import Definitions.hex_ee.hex_6e.Def_ChapterSpectralDirectSum
import Mathlib
import Definitions.hex_9f.hex_b3.Def_ChapterUnboundedSpectralModel
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
open BookProof.UnboundedSpectralModel


noncomputable section

open MeasureTheory Complex
open scoped InnerProductSpace


open BookProof.ChapterUnitaryTransport BookProof.ChapterStoneResolvent
open BookProof.ChapterAbelianGelfandModel BookProof.ChapterSpectralMultiplication
open BookProof.ChapterSpectralDirectSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : UnboundedSelfAdjoint H) {mu : Measure (spectrum ℂ (resOp T))}
  (V : Lp ℂ 2 mu →ₗᵢ[ℂ] H)
  (hV : ∀ u : Lp ℂ 2 mu, V (mulRep mu (coordFn (resOp T)) u) = resOp T (V u))

include hV in

theorem BookProof.UnboundedSpectralModel.mulRep_cayleyFn_eq_zero_inc [IsFiniteMeasure mu] : mulRep mu (cayleyFn T) = 0 := by sorry
