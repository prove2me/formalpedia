-- Prove2me | Theorems.hex_4a.hex_a0.Thm_BookProof_SmOuterFock_smFockHam_sector
-- name    : BookProof.SmOuterFock.smFockHam_sector
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-03T22:38:11.780068+00:00
-- url     : https://prove2.me/theorems/4aa0065c-a3ed-4086-9ebf-7f56d3a172a2
-- title:
--   `BookProof.SmOuterFock.smFockHam_sector` (P : SmParams) (x : smFockCore) (n : ℕ) : ((smFockHam P x : smFockSpace) : ∀ n : ℕ, L2d (n * 163)) n = smSectorHam P n ⟨((x : smFockSpace)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmOuterFock`.
--
--   `BookProof.SmOuterFock.smFockHam_sector` (P : SmParams) (x : smFockCore) (n : ℕ) : ((smFockHam P x : smFockSpace) : ∀ n : ℕ, L2d (n * 163)) n = smSectorHam P n ⟨((x : smFockSpace) : ∀ n : ℕ, L2d (n * 163)) n, x.2.2 n⟩
--
--   Formalization note: Lean 4 identifier `BookProof.SmOuterFock.smFockHam_sector`.

-- Generated from ChapterSmOuterFock.lean — theorem BookProof.SmOuterFock.smFockHam_sector
import Definitions.hex_0f.hex_b1.Def_ChapterSmOneParticle
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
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
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Definitions.hex_90.hex_11.Def_ChapterSmHamiltonian
open BookProof.HermiteProductCore
open BookProof.SmHamiltonian



open MvPolynomial
open BookProof.SmOneParticle BookProof.SmHamiltonian
open BookProof.YangMillsHermite BookProof.YangMillsFriedrichs
open BookProof.HermiteProductCore BookProof.FarisLavine
open BookProof.FriedrichsExtension BookProof.DirectSumEsa
open BookProof.QgOuterFock BookProof.StoneBridge
open BookProof.ChapterStoneResolvent

noncomputable section

theorem BookProof.SmOuterFock.smFockHam_sector (P : SmParams) (x : smFockCore) (n : ℕ) :
    ((smFockHam P x : smFockSpace) : ∀ n : ℕ, L2d (n * 163)) n
      = smSectorHam P n ⟨((x : smFockSpace) : ∀ n : ℕ, L2d (n * 163)) n, x.2.2 n⟩ := by sorry
