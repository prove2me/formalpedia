-- Prove2me | Theorems.hex_74.hex_50.Thm_BookProof_BookBrstYangMills_bosOpN_sub
-- name    : BookProof.BookBrstYangMills.bosOpN_sub
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T13:11:36.559595+00:00
-- url     : https://prove2.me/theorems/745052df-c194-45f9-b809-333f216bc90c
-- title:
--   `BookProof.BookBrstYangMills.bosOpN_sub` (S T : Module.End ℂ (FieldPoly N)) : bosOpN (S - T) = bosOpN S - bosOpN T
-- statement:
--   Prove the following Lean 4 theorem from `ChapterBookBrstYangMills`.
--
--   `BookProof.BookBrstYangMills.bosOpN_sub` (S T : Module.End ℂ (FieldPoly N)) : bosOpN (S - T) = bosOpN S - bosOpN T
--
--   Formalization note: Lean 4 identifier `BookProof.BookBrstYangMills.bosOpN_sub`.

-- Generated from ChapterBookBrstYangMills.lean — theorem BookProof.BookBrstYangMills.bosOpN_sub
import Definitions.hex_b9.hex_e9.Def_ChapterBRSTNilpotent
import Definitions.hex_16.hex_12.Def_ChapterQuantumGravityBrstCharge
import Mathlib
import Definitions.hex_2d.hex_ad.Def_ChapterBookBrstYangMills
import Definitions.hex_77.hex_e3.Def_ChapterYangMillsGhostSector
open BookProof.YangMillsGhost
open BookProof.BookBrstYangMills



open MvPolynomial BookProof.BRSTNilpotent BookProof.QuantumGravityBrstCharge

noncomputable section

variable {N : ℕ} (G : GaugeAlgebra N)

theorem BookProof.BookBrstYangMills.bosOpN_sub (S T : Module.End ℂ (FieldPoly N)) :
    bosOpN (S - T) = bosOpN S - bosOpN T := by sorry
