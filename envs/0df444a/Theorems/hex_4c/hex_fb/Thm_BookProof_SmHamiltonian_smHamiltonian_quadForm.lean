-- Prove2me | Theorems.hex_4c.hex_fb.Thm_BookProof_SmHamiltonian_smHamiltonian_quadForm
-- name    : BookProof.SmHamiltonian.smHamiltonian_quadForm
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T20:09:13.449081+00:00
-- url     : https://prove2.me/theorems/4cfb990e-1ca6-4d50-9f2d-39f377e4f993
-- title:
--   `BookProof.SmHamiltonian.smHamiltonian_quadForm` (P : SmParams) (x : polyGaussCore (d := 163)) : quadForm (smHamiltonian P) x = 1 / 2 * (∑ m, ‖((smPi m x : polyGaussCore (d := 163)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmHamiltonian`.
--
--   `BookProof.SmHamiltonian.smHamiltonian_quadForm` (P : SmParams) (x : polyGaussCore (d := 163)) : quadForm (smHamiltonian P) x = 1 / 2 * (∑ m, ‖((smPi m x : polyGaussCore (d := 163)) : L2d 163)‖ ^ 2) + 1 / 2 * ∑ r, ‖((smField P r x : polyGaussCore (d := 163)) : L2d 163)‖ ^ 2
--
--   Formalization note: Lean 4 identifier `BookProof.SmHamiltonian.smHamiltonian_quadForm`.

-- Generated from ChapterSmHamiltonian.lean — theorem BookProof.SmHamiltonian.smHamiltonian_quadForm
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

theorem BookProof.SmHamiltonian.smHamiltonian_quadForm (P : SmParams) (x : polyGaussCore (d := 163)) :
    quadForm (smHamiltonian P) x
      = 1 / 2 * (∑ m, ‖((smPi m x : polyGaussCore (d := 163)) : L2d 163)‖ ^ 2)
        + 1 / 2 * ∑ r, ‖((smField P r x : polyGaussCore (d := 163)) : L2d 163)‖ ^ 2 := by sorry
