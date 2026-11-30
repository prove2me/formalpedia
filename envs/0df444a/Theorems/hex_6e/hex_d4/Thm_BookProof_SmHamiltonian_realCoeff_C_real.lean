-- Prove2me | Theorems.hex_6e.hex_d4.Thm_BookProof_SmHamiltonian_realCoeff_C_real
-- name    : BookProof.SmHamiltonian.realCoeff_C_real
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T13:58:06.804478+00:00
-- url     : https://prove2.me/theorems/6ed490fc-b42e-4e5d-b8f5-f3f2d4b05025
-- title:
--   `BookProof.SmHamiltonian.realCoeff_C_real` {d : ℕ} (t : ℝ) : RealCoeff (C ((t : ℝ) : ℂ) : MvPolynomial (Fin d) ℂ)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmHamiltonian`.
--
--   `BookProof.SmHamiltonian.realCoeff_C_real` {d : ℕ} (t : ℝ) : RealCoeff (C ((t : ℝ) : ℂ) : MvPolynomial (Fin d) ℂ)
--
--   Formalization note: Lean 4 identifier `BookProof.SmHamiltonian.realCoeff_C_real`.

-- Generated from ChapterSmHamiltonian.lean — theorem BookProof.SmHamiltonian.realCoeff_C_real
import Definitions.hex_0f.hex_b1.Def_ChapterSmOneParticle
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Mathlib
import Definitions.hex_90.hex_11.Def_ChapterSmHamiltonian
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
open BookProof.YangMillsHermite
open BookProof.SmHamiltonian



open MvPolynomial
open BookProof.SmOneParticle
open BookProof.YangMillsHermite BookProof.YangMillsFriedrichs
open BookProof.HermiteProductCore BookProof.FarisLavine
open BookProof.FriedrichsExtension

noncomputable section

theorem BookProof.SmHamiltonian.realCoeff_C_real {d : ℕ} (t : ℝ) :
    RealCoeff (C ((t : ℝ) : ℂ) : MvPolynomial (Fin d) ℂ) := by sorry
