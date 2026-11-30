-- Prove2me | Theorems.hex_ce.hex_d3.Thm_BookProof_SmOuterFock_smSector_friedrichs_extension
-- name    : BookProof.SmOuterFock.smSector_friedrichs_extension
-- status  : Open
-- author  : @leonardopedro
-- created : 2026-11-03T22:36:54.780848+00:00
-- url     : https://prove2.me/theorems/ced3fbb9-ff21-4c10-b86d-01b8161d98a8
-- title:
--   `BookProof.SmOuterFock.smSector_friedrichs_extension` (P : SmParams) (n : ℕ) : ∃ (Dom : Submodule ℂ (L2d (n * 163))) (A : Dom →ₗ[ℂ] L2d (n * 163)), IsPositiveSelfAdjointExtension (
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmOuterFock`.
--
--   `BookProof.SmOuterFock.smSector_friedrichs_extension` (P : SmParams) (n : ℕ) : ∃ (Dom : Submodule ℂ (L2d (n * 163))) (A : Dom →ₗ[ℂ] L2d (n * 163)), IsPositiveSelfAdjointExtension (smSectorHam P n) A
--
--   Formalization note: Lean 4 identifier `BookProof.SmOuterFock.smSector_friedrichs_extension`.

-- Generated from ChapterSmOuterFock.lean — theorem BookProof.SmOuterFock.smSector_friedrichs_extension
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

theorem BookProof.SmOuterFock.smSector_friedrichs_extension (P : SmParams) (n : ℕ) :
    ∃ (Dom : Submodule ℂ (L2d (n * 163))) (A : Dom →ₗ[ℂ] L2d (n * 163)),
      IsPositiveSelfAdjointExtension (smSectorHam P n) A := by sorry
