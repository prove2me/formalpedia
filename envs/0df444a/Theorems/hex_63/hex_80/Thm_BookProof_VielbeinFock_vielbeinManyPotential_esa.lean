-- Prove2me | Theorems.hex_63.hex_80.Thm_BookProof_VielbeinFock_vielbeinManyPotential_esa
-- name    : BookProof.VielbeinFock.vielbeinManyPotential_esa
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T16:50:49.215054+00:00
-- url     : https://prove2.me/theorems/6380f438-be5d-47c8-9c61-4f66477c61b6
-- title:
--   `BookProof.VielbeinFock.vielbeinManyPotential_esa` (M alpha : ℝ) (d : ℕ) (om : Fin d → ℝ) (n : ℕ) : EssentiallySelfAdjointOn (ccDomain (vielbeinSector d n)) (opCc (vielbeinManyPote
-- statement:
--   Prove the following Lean 4 theorem from `ChapterVielbeinFiberFock`.
--
--   `BookProof.VielbeinFock.vielbeinManyPotential_esa` (M alpha : ℝ) (d : ℕ) (om : Fin d → ℝ) (n : ℕ) : EssentiallySelfAdjointOn (ccDomain (vielbeinSector d n)) (opCc (vielbeinManyPotential M alpha d om n) (contDiff_vielbeinManyPotential M alpha d om n))
--
--   Formalization note: Lean 4 identifier `BookProof.VielbeinFock.vielbeinManyPotential_esa`.

-- Generated from ChapterVielbeinFiberFock.lean — theorem BookProof.VielbeinFock.vielbeinManyPotential_esa
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_1f.hex_4c.Def_ChapterScalaronFockEsa
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_2e.hex_f8.Def_ChapterVielbeinFiberFock
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
open BookProof.ScalaronEsa
open BookProof.VielbeinFock


open Filter Topology MeasureTheory


open BookProof.Starobinsky BookProof.ScalaronEsa BookProof.ScalaronFock
open BookProof.DirectSumEsa BookProof.StoneBridge BookProof.EsaClosure
open BookProof.FarisLavine BookProof.ChapterStoneResolvent

noncomputable section

theorem BookProof.VielbeinFock.vielbeinManyPotential_esa (M alpha : ℝ) (d : ℕ) (om : Fin d → ℝ) (n : ℕ) :
    EssentiallySelfAdjointOn (ccDomain (vielbeinSector d n))
      (opCc (vielbeinManyPotential M alpha d om n)
        (contDiff_vielbeinManyPotential M alpha d om n)) := by sorry
