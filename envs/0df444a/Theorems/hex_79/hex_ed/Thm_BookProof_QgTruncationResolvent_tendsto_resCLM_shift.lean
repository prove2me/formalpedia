-- Prove2me | Theorems.hex_79.hex_ed.Thm_BookProof_QgTruncationResolvent_tendsto_resCLM_shift
-- name    : BookProof.QgTruncationResolvent.tendsto_resCLM_shift
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-27T05:36:49.141094+00:00
-- url     : https://prove2.me/theorems/79edc5cb-3943-4b10-af1f-d873551b34ba
-- title:
--   `BookProof.QgTruncationResolvent.tendsto_resCLM_shift` (T : UnboundedSelfAdjoint F) (S : ℕ → UnboundedSelfAdjoint F) {x : F} (hT : x ∈ T.domain) (hS : ∀ n, x ∈ (S n).domain) (hconv
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgTruncationResolvent`.
--
--   `BookProof.QgTruncationResolvent.tendsto_resCLM_shift` (T : UnboundedSelfAdjoint F) (S : ℕ → UnboundedSelfAdjoint F) {x : F} (hT : x ∈ T.domain) (hS : ∀ n, x ∈ (S n).domain) (hconv : Tendsto (fun n => (S n).op ⟨x, hS n⟩) atTop (𝓝 (T.op ⟨x, hT⟩))) : Tendsto (fun n => (S n).resCLM 1 (T.shift 1 ⟨x, hT⟩)) atTop (𝓝 (T.resCLM 1 (T.shift 1 ⟨x, hT⟩)))
--
--   Formalization note: Lean 4 identifier `BookProof.QgTruncationResolvent.tendsto_resCLM_shift`.

-- Generated from ChapterQgTruncationResolvent.lean — theorem BookProof.QgTruncationResolvent.tendsto_resCLM_shift
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Mathlib
import Definitions.hex_e2.hex_f9.Def_ChapterQgTruncationResolvent
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
import Definitions.hex_78.hex_d5.Def_ChapterQgTimeIndependentFlow
open BookProof.QgTruncationResolvent



open Filter Topology
open BookProof.FarisLavine BookProof.EsaClosure BookProof.StoneBridge
open BookProof.ChapterStoneResolvent BookProof.ChapterSirkTrotterKato
open BookProof.QgOuterFockCoreFL BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.ScalaronEsa BookProof.DirectSumEsa

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem BookProof.QgTruncationResolvent.tendsto_resCLM_shift (T : UnboundedSelfAdjoint F) (S : ℕ → UnboundedSelfAdjoint F)
    {x : F} (hT : x ∈ T.domain) (hS : ∀ n, x ∈ (S n).domain)
    (hconv : Tendsto (fun n => (S n).op ⟨x, hS n⟩) atTop (𝓝 (T.op ⟨x, hT⟩))) :
    Tendsto (fun n => (S n).resCLM 1 (T.shift 1 ⟨x, hT⟩)) atTop
      (𝓝 (T.resCLM 1 (T.shift 1 ⟨x, hT⟩))) := by sorry
