-- Prove2me | Theorems.hex_90.hex_f6.Thm_BookProof_UnboundedSpectralModel_model_mem_inc
-- name    : BookProof.UnboundedSpectralModel.model_mem_inc
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-21T14:00:09.771714+00:00
-- url     : https://prove2.me/theorems/90f60d4c-0c13-43fe-b3b0-f37c49a1c52a
-- title:
--   `BookProof.UnboundedSpectralModel.model_mem_inc` (u : Lp ℂ 2 mu) : V (mulRep mu (coordFn (resOp T)) u) ∈ T.domain
-- statement:
--   Prove the following Lean 4 theorem from `ChapterUnboundedSpectralModel`.
--
--   `BookProof.UnboundedSpectralModel.model_mem_inc` (u : Lp ℂ 2 mu) : V (mulRep mu (coordFn (resOp T)) u) ∈ T.domain
--
--   Formalization note: Lean 4 identifier `BookProof.UnboundedSpectralModel.model_mem_inc`.
--
--   Replaces the unuploadable node `BookProof_UnboundedSpectralModel_model_mem`, whose statement name is already declared inside its published definition bundle; the `_inc` suffix publishes the same statement as its own node.

-- Generated from ChapterUnboundedSpectralModel.lean — theorem BookProof.UnboundedSpectralModel.model_mem_inc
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

theorem BookProof.UnboundedSpectralModel.model_mem_inc (u : Lp ℂ 2 mu) : V (mulRep mu (coordFn (resOp T)) u) ∈ T.domain := by sorry
