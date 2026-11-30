-- Prove2me | Theorems.hex_a9.hex_84.Thm_BookProof_VielbeinFock_shearEnergy_apply
-- name    : BookProof.VielbeinFock.shearEnergy_apply
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T16:49:54.7172+00:00
-- url     : https://prove2.me/theorems/a9846446-d145-441b-bc06-bc31ce1c0bb2
-- title:
--   `BookProof.VielbeinFock.shearEnergy_apply` (d : ℕ) (om : Fin d → ℝ) (n : ℕ) (j : Fin n) (x : vielbeinSector d n) : shearEnergy d om n j x = ∑ i : Fin d, om i ^ 2 / 2 * (x (j, i.cas
-- statement:
--   Prove the following Lean 4 theorem from `ChapterVielbeinFiberFock`.
--
--   `BookProof.VielbeinFock.shearEnergy_apply` (d : ℕ) (om : Fin d → ℝ) (n : ℕ) (j : Fin n) (x : vielbeinSector d n) : shearEnergy d om n j x = ∑ i : Fin d, om i ^ 2 / 2 * (x (j, i.castSucc)) ^ 2
--
--   Formalization note: Lean 4 identifier `BookProof.VielbeinFock.shearEnergy_apply`.

-- Generated from ChapterVielbeinFiberFock.lean — theorem BookProof.VielbeinFock.shearEnergy_apply
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_1f.hex_4c.Def_ChapterScalaronFockEsa
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_2e.hex_f8.Def_ChapterVielbeinFiberFock
open BookProof.VielbeinFock


open Filter Topology MeasureTheory


open BookProof.Starobinsky BookProof.ScalaronEsa BookProof.ScalaronFock
open BookProof.DirectSumEsa BookProof.StoneBridge BookProof.EsaClosure
open BookProof.FarisLavine BookProof.ChapterStoneResolvent

noncomputable section

theorem BookProof.VielbeinFock.shearEnergy_apply (d : ℕ) (om : Fin d → ℝ) (n : ℕ) (j : Fin n)
    (x : vielbeinSector d n) :
    shearEnergy d om n j x = ∑ i : Fin d, om i ^ 2 / 2 * (x (j, i.castSucc)) ^ 2 := by sorry
