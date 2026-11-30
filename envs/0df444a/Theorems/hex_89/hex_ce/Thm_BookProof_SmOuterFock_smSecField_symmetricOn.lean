-- Prove2me | Theorems.hex_89.hex_ce.Thm_BookProof_SmOuterFock_smSecField_symmetricOn
-- name    : BookProof.SmOuterFock.smSecField_symmetricOn
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-03T22:36:50.343786+00:00
-- url     : https://prove2.me/theorems/89ceb81d-61a7-4327-908e-af09bb0a6b76
-- title:
--   `BookProof.SmOuterFock.smSecField_symmetricOn` (P : SmParams) (n : ℕ) (r : Fin (n * 49)) : SymmetricOn (polyGaussCore (d := n * 163)) ((polyGaussCore (d := n * 163)).subtype.comp (
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmOuterFock`.
--
--   `BookProof.SmOuterFock.smSecField_symmetricOn` (P : SmParams) (n : ℕ) (r : Fin (n * 49)) : SymmetricOn (polyGaussCore (d := n * 163)) ((polyGaussCore (d := n * 163)).subtype.comp (smSecField P n r))
--
--   Formalization note: Lean 4 identifier `BookProof.SmOuterFock.smSecField_symmetricOn`.

-- Generated from ChapterSmOuterFock.lean — theorem BookProof.SmOuterFock.smSecField_symmetricOn
import Definitions.hex_0f.hex_b1.Def_ChapterSmOneParticle
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_1f.hex_1a.Def_ChapterSmOuterFock
import Definitions.hex_b1.hex_5d.Def_ChapterF7
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_90.hex_11.Def_ChapterSmHamiltonian
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_b1.hex_5d.Def_ChapterF7
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Definitions.hex_90.hex_11.Def_ChapterSmHamiltonian
open BookProof.ChapterF7
open BookProof.HermiteProductCore
open BookProof.SmHamiltonian
open BookProof.YangMillsHermite



open MvPolynomial
open BookProof.SmOneParticle BookProof.SmHamiltonian
open BookProof.YangMillsHermite BookProof.YangMillsFriedrichs
open BookProof.HermiteProductCore BookProof.FarisLavine
open BookProof.FriedrichsExtension BookProof.DirectSumEsa
open BookProof.QgOuterFock BookProof.StoneBridge
open BookProof.ChapterStoneResolvent

noncomputable section

theorem BookProof.SmOuterFock.smSecField_symmetricOn (P : SmParams) (n : ℕ) (r : Fin (n * 49)) :
    SymmetricOn (polyGaussCore (d := n * 163))
      ((polyGaussCore (d := n * 163)).subtype.comp (smSecField P n r)) := by sorry
