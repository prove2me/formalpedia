-- Prove2me | Theorems.hex_a7.hex_e5.Thm_BookProof_QgTruncationResolvent_momWindow_exhausts
-- name    : BookProof.QgTruncationResolvent.momWindow_exhausts
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T22:56:25.609757+00:00
-- url     : https://prove2.me/theorems/a7e52e91-05f1-44eb-9181-08926745fb61
-- title:
--   `BookProof.QgTruncationResolvent.momWindow_exhausts` (F : Finset CMode) : ∀ᶠ n : ℕ in atTop, ∀ a ∈ F, a ∈ momWindow n
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgTruncationResolvent`.
--
--   `BookProof.QgTruncationResolvent.momWindow_exhausts` (F : Finset CMode) : ∀ᶠ n : ℕ in atTop, ∀ a ∈ F, a ∈ momWindow n
--
--   Formalization note: Lean 4 identifier `BookProof.QgTruncationResolvent.momWindow_exhausts`.

-- Generated from ChapterQgTruncationResolvent.lean — theorem BookProof.QgTruncationResolvent.momWindow_exhausts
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
import Definitions.hex_78.hex_d5.Def_ChapterQgTimeIndependentFlow
import Definitions.hex_75.hex_4b.Def_ChapterQgContinuumModeInstance
open BookProof.QgTruncationResolvent



open Filter Topology
open BookProof.FarisLavine BookProof.EsaClosure BookProof.StoneBridge
open BookProof.ChapterStoneResolvent BookProof.ChapterSirkTrotterKato
open BookProof.QgOuterFockCoreFL BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.ScalaronEsa BookProof.DirectSumEsa
open BookProof.QgContinuumModeInstance

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable {ι : Type*}
variable (W : WallPot) (Q : QgModeData ι)

theorem BookProof.QgTruncationResolvent.momWindow_exhausts (F : Finset CMode) :
    ∀ᶠ n : ℕ in atTop, ∀ a ∈ F, a ∈ momWindow n := by sorry
