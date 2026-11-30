-- Prove2me | Theorems.hex_cb.hex_af.Thm_BookProof_QgTruncationResolvent_secCore_dense
-- name    : BookProof.QgTruncationResolvent.secCore_dense
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-05T13:11:23.717196+00:00
-- url     : https://prove2.me/theorems/cbaf2917-366c-493d-a6dd-6d972a9c2cdc
-- title:
--   `BookProof.QgTruncationResolvent.secCore_dense` : Dense ((secCore (ι
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgTruncationResolvent`.
--
--   `BookProof.QgTruncationResolvent.secCore_dense` : Dense ((secCore (ι
--
--   Formalization note: Lean 4 identifier `BookProof.QgTruncationResolvent.secCore_dense`.

-- Generated from ChapterQgTruncationResolvent.lean — theorem BookProof.QgTruncationResolvent.secCore_dense
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Mathlib
import Definitions.hex_e2.hex_f9.Def_ChapterQgTruncationResolvent
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
open BookProof.ScalaronEsa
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

theorem BookProof.QgTruncationResolvent.secCore_dense :
    Dense ((secCore (ι := ι) : Submodule ℂ (Sec ι)) : Set (Sec ι)) := by sorry
