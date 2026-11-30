-- Prove2me | Theorems.hex_61.hex_29.Thm_BookProof_SmComparisonFull_sm_N_full_stone_flow
-- name    : BookProof.SmComparisonFull.sm_N_full_stone_flow
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T17:55:36.949741+00:00
-- url     : https://prove2.me/theorems/61293715-c550-4f86-906a-82f06564edf2
-- title:
--   `BookProof.SmComparisonFull.sm_N_full_stone_flow` : ∃ (G : UnboundedSelfAdjoint smFullChain.space.carrier) (U : ℝ → (smFullChain.space.carrier →L[ℂ] smFullChain.space.carrier)), Is
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmComparisonFull`.
--
--   `BookProof.SmComparisonFull.sm_N_full_stone_flow` : ∃ (G : UnboundedSelfAdjoint smFullChain.space.carrier) (U : ℝ → (smFullChain.space.carrier →L[ℂ] smFullChain.space.carrier)), IsSelfAdjointExtension smFullChain.op G.op ∧ IsStoneFlow G U
--
--   Formalization note: Lean 4 identifier `BookProof.SmComparisonFull.sm_N_full_stone_flow`.

-- Generated from ChapterSmComparisonFull.lean — theorem BookProof.SmComparisonFull.sm_N_full_stone_flow
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_24.hex_ea.Def_ChapterTensorSumChain
import Definitions.hex_67.hex_8c.Def_ChapterSmComparison
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_6a.hex_76.Def_ChapterSmComparisonFull
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
open BookProof.EsaClosure
open BookProof.StoneBridge



open BookProof.FarisLavine
open BookProof.ScalaronEsa
open BookProof.StoneBridge BookProof.ChapterStoneResolvent BookProof.EsaClosure
open MeasureTheory

noncomputable section

theorem BookProof.SmComparisonFull.sm_N_full_stone_flow :
    ∃ (G : UnboundedSelfAdjoint smFullChain.space.carrier)
      (U : ℝ → (smFullChain.space.carrier →L[ℂ] smFullChain.space.carrier)),
      IsSelfAdjointExtension smFullChain.op G.op ∧ IsStoneFlow G U := by sorry
