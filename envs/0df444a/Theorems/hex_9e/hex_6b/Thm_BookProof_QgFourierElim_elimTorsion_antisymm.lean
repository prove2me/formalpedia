-- Prove2me | Theorems.hex_9e.hex_6b.Thm_BookProof_QgFourierElim_elimTorsion_antisymm
-- name    : BookProof.QgFourierElim.elimTorsion_antisymm
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-01T21:27:59.026267+00:00
-- url     : https://prove2.me/theorems/9e6b4fb1-e2b9-4992-89b0-5f7243c0df91
-- title:
--   `BookProof.QgFourierElim.elimTorsion_antisymm` (k : Mom) (mu nu i : Fin 3) (z : CMode) : elimTorsion k nu mu i z = -elimTorsion k mu nu i z
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgFourierElimination`.
--
--   `BookProof.QgFourierElim.elimTorsion_antisymm` (k : Mom) (mu nu i : Fin 3) (z : CMode) : elimTorsion k nu mu i z = -elimTorsion k mu nu i z
--
--   Formalization note: Lean 4 identifier `BookProof.QgFourierElim.elimTorsion_antisymm`.

-- Generated from ChapterQgFourierElimination.lean — theorem BookProof.QgFourierElim.elimTorsion_antisymm
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_c2.hex_4e.Def_ChapterQgVielbeinModeInstance
import Definitions.hex_75.hex_4b.Def_ChapterQgContinuumModeInstance
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_4f.hex_6d.Def_ChapterA4
import Mathlib
import Definitions.hex_fb.hex_be.Def_ChapterQgFourierElimination
import Definitions.hex_1f.hex_83.Def_ChapterQgOuterFockFlow



open BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.QgVielbeinModeInstance BookProof.QgContinuumModeInstance
open BookProof.FarisLavine BookProof.QgOuterFockCoreFL

noncomputable section

theorem BookProof.QgFourierElim.elimTorsion_antisymm (k : Mom) (mu nu i : Fin 3) (z : CMode) :
    elimTorsion k nu mu i z = -elimTorsion k mu nu i z := by sorry
