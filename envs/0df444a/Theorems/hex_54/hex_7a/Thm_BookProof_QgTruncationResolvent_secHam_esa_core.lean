-- Prove2me | Theorems.hex_54.hex_7a.Thm_BookProof_QgTruncationResolvent_secHam_esa_core
-- name    : BookProof.QgTruncationResolvent.secHam_esa_core
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-05T13:11:24.644424+00:00
-- url     : https://prove2.me/theorems/547acf37-8850-4637-bb37-1eaa7ca663ff
-- title:
--   `BookProof.QgTruncationResolvent.secHam_esa_core` : EssentiallySelfAdjointOn (secCore (ι
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgTruncationResolvent`.
--
--   `BookProof.QgTruncationResolvent.secHam_esa_core` : EssentiallySelfAdjointOn (secCore (ι
--
--   Formalization note: Lean 4 identifier `BookProof.QgTruncationResolvent.secHam_esa_core`.

-- Generated from ChapterQgTruncationResolvent.lean — theorem BookProof.QgTruncationResolvent.secHam_esa_core
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Mathlib
import Definitions.hex_e2.hex_f9.Def_ChapterQgTruncationResolvent
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
open BookProof.ScalaronFiberFL
open BookProof.ScalaronFiberFL.WallPot
open BookProof.QgTruncationResolvent



open Filter Topology
open BookProof.FarisLavine BookProof.EsaClosure BookProof.StoneBridge
open BookProof.ChapterStoneResolvent BookProof.ChapterSirkTrotterKato
open BookProof.QgOuterFockCoreFL BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.ScalaronEsa BookProof.DirectSumEsa

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable {ι : Type*}
variable (W : WallPot) (Q : QgModeData ι)

theorem BookProof.QgTruncationResolvent.secHam_esa_core : EssentiallySelfAdjointOn (secCore (ι := ι)) (secHam W Q) := by sorry
