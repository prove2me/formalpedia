-- Prove2me | Theorems.hex_57.hex_9a.Thm_BookProof_QuantumGravityFock_qgGradedHam_symmetricOn
-- name    : BookProof.QuantumGravityFock.qgGradedHam_symmetricOn
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T23:38:00.652915+00:00
-- url     : https://prove2.me/theorems/579a0f9d-ac1f-4c71-b7c0-eea47235ad89
-- title:
--   `BookProof.QuantumGravityFock.qgGradedHam_symmetricOn` (omega g : ℕ → ℝ) : SymmetricOn (lpFiniteModes GradedIdx) ((lpFiniteModes GradedIdx).subtype.comp (qgGradedHam omega g))
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQuantumGravityFock`.
--
--   `BookProof.QuantumGravityFock.qgGradedHam_symmetricOn` (omega g : ℕ → ℝ) : SymmetricOn (lpFiniteModes GradedIdx) ((lpFiniteModes GradedIdx).subtype.comp (qgGradedHam omega g))
--
--   Formalization note: Lean 4 identifier `BookProof.QuantumGravityFock.qgGradedHam_symmetricOn`.

-- Generated from ChapterQuantumGravityFock.lean — theorem BookProof.QuantumGravityFock.qgGradedHam_symmetricOn
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_1a.hex_66.Def_ChapterNavierStokesFockSpace
import Definitions.hex_dd.hex_cc.Def_ChapterNavierStokesFullEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Mathlib
import Definitions.hex_62.hex_ed.Def_ChapterQuantumGravityFock
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
open BookProof.QuantumGravityFock



open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.NavierStokesFlow.FockOfFock BookProof.NavierStokesFlow.FullEsa
open BookProof.FarisLavine BookProof.StoneBridge BookProof.EsaClosure
open BookProof.ChapterStoneResolvent BookProof.YangMillsFriedrichs
open BookProof.HermiteGalerkin BookProof.HashimotoShiftInvert
open BookProof.FockSecondQuantization

noncomputable section

theorem BookProof.QuantumGravityFock.qgGradedHam_symmetricOn (omega g : ℕ → ℝ) :
    SymmetricOn (lpFiniteModes GradedIdx)
      ((lpFiniteModes GradedIdx).subtype.comp (qgGradedHam omega g)) := by sorry
