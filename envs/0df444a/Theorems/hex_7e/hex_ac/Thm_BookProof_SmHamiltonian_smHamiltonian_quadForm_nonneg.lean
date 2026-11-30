-- Prove2me | Theorems.hex_7e.hex_ac.Thm_BookProof_SmHamiltonian_smHamiltonian_quadForm_nonneg
-- name    : BookProof.SmHamiltonian.smHamiltonian_quadForm_nonneg
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T23:17:39.540545+00:00
-- url     : https://prove2.me/theorems/7eac28f7-7d96-4c7d-9ec8-2b415b794087
-- title:
--   `BookProof.SmHamiltonian.smHamiltonian_quadForm_nonneg` (P : SmParams) (x : polyGaussCore (d := 163)) : 0 ≤ quadForm (smHamiltonian P) x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmHamiltonian`.
--
--   `BookProof.SmHamiltonian.smHamiltonian_quadForm_nonneg` (P : SmParams) (x : polyGaussCore (d := 163)) : 0 ≤ quadForm (smHamiltonian P) x
--
--   Formalization note: Lean 4 identifier `BookProof.SmHamiltonian.smHamiltonian_quadForm_nonneg`.

-- Generated from ChapterSmHamiltonian.lean — theorem BookProof.SmHamiltonian.smHamiltonian_quadForm_nonneg
import Definitions.hex_0f.hex_b1.Def_ChapterSmOneParticle
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Mathlib
import Definitions.hex_90.hex_11.Def_ChapterSmHamiltonian
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
open BookProof.HermiteProductCore
open BookProof.YangMillsFriedrichs
open BookProof.SmHamiltonian



open MvPolynomial
open BookProof.SmOneParticle
open BookProof.YangMillsHermite BookProof.YangMillsFriedrichs
open BookProof.HermiteProductCore BookProof.FarisLavine
open BookProof.FriedrichsExtension

noncomputable section

variable {D : ℕ}

theorem BookProof.SmHamiltonian.smHamiltonian_quadForm_nonneg (P : SmParams) (x : polyGaussCore (d := 163)) :
    0 ≤ quadForm (smHamiltonian P) x := by sorry
