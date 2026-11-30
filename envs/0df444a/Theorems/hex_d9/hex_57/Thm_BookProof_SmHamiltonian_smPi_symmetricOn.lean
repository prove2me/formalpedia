-- Prove2me | Theorems.hex_d9.hex_57.Thm_BookProof_SmHamiltonian_smPi_symmetricOn
-- name    : BookProof.SmHamiltonian.smPi_symmetricOn
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T14:01:33.860991+00:00
-- url     : https://prove2.me/theorems/d95788fe-c135-4fe2-a21d-2470f19c06a1
-- title:
--   `BookProof.SmHamiltonian.smPi_symmetricOn` (m : Fin 40) : SymmetricOn (polyGaussCore (d := 163)) ((polyGaussCore (d := 163)).subtype.comp (smPi m))
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmHamiltonian`.
--
--   `BookProof.SmHamiltonian.smPi_symmetricOn` (m : Fin 40) : SymmetricOn (polyGaussCore (d := 163)) ((polyGaussCore (d := 163)).subtype.comp (smPi m))
--
--   Formalization note: Lean 4 identifier `BookProof.SmHamiltonian.smPi_symmetricOn`.

-- Generated from ChapterSmHamiltonian.lean — theorem BookProof.SmHamiltonian.smPi_symmetricOn
import Definitions.hex_0f.hex_b1.Def_ChapterSmOneParticle
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Mathlib
import Definitions.hex_90.hex_11.Def_ChapterSmHamiltonian
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
open BookProof.HermiteProductCore
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.YangMillsHermite
open BookProof.SmHamiltonian



open MvPolynomial
open BookProof.SmOneParticle
open BookProof.YangMillsHermite BookProof.YangMillsFriedrichs
open BookProof.HermiteProductCore BookProof.FarisLavine
open BookProof.FriedrichsExtension

noncomputable section

variable {D : ℕ}

theorem BookProof.SmHamiltonian.smPi_symmetricOn (m : Fin 40) :
    SymmetricOn (polyGaussCore (d := 163))
      ((polyGaussCore (d := 163)).subtype.comp (smPi m)) := by sorry
