-- Prove2me | Theorems.hex_7d.hex_d3.Thm_BookProof_YangMillsCertificateSeam_valid_of_checkBounds
-- name    : BookProof.YangMillsCertificateSeam.valid_of_checkBounds
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T13:23:27.877966+00:00
-- url     : https://prove2.me/theorems/7dd37492-ba74-4b08-8968-05e5ca458c48
-- title:
--   `BookProof.YangMillsCertificateSeam.valid_of_checkBounds` {c : MatrixBoundRecord} (h : c.checkBounds = true) : c.Valid
-- statement:
--   Prove the following Lean 4 theorem from `ChapterYangMillsCertificateSeam`.
--
--   `BookProof.YangMillsCertificateSeam.valid_of_checkBounds` {c : MatrixBoundRecord} (h : c.checkBounds = true) : c.Valid
--
--   Formalization note: Lean 4 identifier `BookProof.YangMillsCertificateSeam.valid_of_checkBounds`.

-- Generated from ChapterYangMillsCertificateSeam.lean — theorem BookProof.YangMillsCertificateSeam.valid_of_checkBounds
import Definitions.hex_f8.hex_ed.Def_ChapterSirkCertificateReader
import Definitions.hex_1c.hex_ec.Def_ChapterSchurGershgorinGap
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_c0.hex_30.Def_ChapterTruncationGapLift
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_97.hex_57.Def_ChapterYangMillsFockGapChain
import Mathlib
import Definitions.hex_68.hex_76.Def_ChapterYangMillsCertificateSeam
open BookProof.YangMillsCertificateSeam


noncomputable section


open BookProof.SirkCertificateReader
open BookProof.SchurGershgorin
open BookProof.FarisLavine BookProof.HermiteGalerkin BookProof.TruncationGapLift
open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.YangMillsHermite BookProof.HermiteProductCore
open BookProof.YangMillsFriedrichs BookProof.YangMillsFockGapChain

theorem BookProof.YangMillsCertificateSeam.valid_of_checkBounds {c : MatrixBoundRecord} (h : c.checkBounds = true) : c.Valid := by sorry
