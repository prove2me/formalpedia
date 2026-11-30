-- Prove2me | Theorems.hex_68.hex_79.Thm_BookProof_SmOuterFock_smSectorHam_symmetricOn
-- name    : BookProof.SmOuterFock.smSectorHam_symmetricOn
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-03T22:36:52.6022+00:00
-- url     : https://prove2.me/theorems/6879aace-a141-48e8-b183-d5078d1a9eea
-- title:
--   `BookProof.SmOuterFock.smSectorHam_symmetricOn` (P : SmParams) (n : ℕ) : SymmetricOn (polyGaussCore (d := n * 163)) (smSectorHam P n)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmOuterFock`.
--
--   `BookProof.SmOuterFock.smSectorHam_symmetricOn` (P : SmParams) (n : ℕ) : SymmetricOn (polyGaussCore (d := n * 163)) (smSectorHam P n)
--
--   Formalization note: Lean 4 identifier `BookProof.SmOuterFock.smSectorHam_symmetricOn`.

-- Generated from ChapterSmOuterFock.lean — theorem BookProof.SmOuterFock.smSectorHam_symmetricOn
import Definitions.hex_0f.hex_b1.Def_ChapterSmOneParticle
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_1f.hex_1a.Def_ChapterSmOuterFock
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_90.hex_11.Def_ChapterSmHamiltonian
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Definitions.hex_90.hex_11.Def_ChapterSmHamiltonian
open BookProof.HermiteProductCore
open BookProof.SmHamiltonian
open BookProof.YangMillsFriedrichs



open MvPolynomial
open BookProof.SmOneParticle BookProof.SmHamiltonian
open BookProof.YangMillsHermite BookProof.YangMillsFriedrichs
open BookProof.HermiteProductCore BookProof.FarisLavine
open BookProof.FriedrichsExtension BookProof.DirectSumEsa
open BookProof.QgOuterFock BookProof.StoneBridge
open BookProof.ChapterStoneResolvent

noncomputable section

theorem BookProof.SmOuterFock.smSectorHam_symmetricOn (P : SmParams) (n : ℕ) :
    SymmetricOn (polyGaussCore (d := n * 163)) (smSectorHam P n) := by sorry
