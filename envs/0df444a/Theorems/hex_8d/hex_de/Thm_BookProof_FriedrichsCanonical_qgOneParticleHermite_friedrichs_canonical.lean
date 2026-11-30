-- Prove2me | Theorems.hex_8d.hex_de.Thm_BookProof_FriedrichsCanonical_qgOneParticleHermite_friedrichs_canonical
-- name    : BookProof.FriedrichsCanonical.qgOneParticleHermite_friedrichs_canonical
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-03T13:45:47.224202+00:00
-- url     : https://prove2.me/theorems/8dde8a80-9109-4742-aea3-08e2386642a0
-- title:
--   `BookProof.FriedrichsCanonical.qgOneParticleHermite_friedrichs_canonical` (M alpha : ℝ) (hM : 0 < M) (halpha : 0 < alpha) : IsPositiveSelfAdjointExtension (hamCore (scalaronW M alp
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFriedrichsCanonical`.
--
--   `BookProof.FriedrichsCanonical.qgOneParticleHermite_friedrichs_canonical` (M alpha : ℝ) (hM : 0 < M) (halpha : 0 < alpha) : IsPositiveSelfAdjointExtension (hamCore (scalaronW M alpha) (continuous_scalaronW M alpha) (expBounded_scalaronW M alpha hM)) (friedrichsOp (qgScalaronPosSymOp M alpha hM halpha) (qgScalaronPosSymOp_dense M alpha hM halpha))
--
--   Formalization note: Lean 4 identifier `BookProof.FriedrichsCanonical.qgOneParticleHermite_friedrichs_canonical`.

-- Generated from ChapterFriedrichsCanonical.lean — theorem BookProof.FriedrichsCanonical.qgOneParticleHermite_friedrichs_canonical
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Mathlib
import Definitions.hex_2f.hex_a3.Def_ChapterFriedrichsCanonical
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_2f.hex_a3.Def_ChapterFriedrichsCanonical
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Theorems.hex_6e.hex_72.Thm_BookProof_FriedrichsCanonical_qgScalaronPosSymOp_dense
open BookProof.HermiteProductCore
open BookProof.QgHermiteFriedrichs
open BookProof.YangMillsFriedrichs
open BookProof.FriedrichsCanonical



open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.HashimotoShiftInvert
open BookProof.FriedrichsExtension BookProof.FriedrichsExtension.FormDom

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable {D : Submodule ℂ F}

theorem BookProof.FriedrichsCanonical.qgOneParticleHermite_friedrichs_canonical (M alpha : ℝ) (hM : 0 < M) (halpha : 0 < alpha) :
    IsPositiveSelfAdjointExtension
      (hamCore (scalaronW M alpha) (continuous_scalaronW M alpha) (expBounded_scalaronW M alpha hM))
      (friedrichsOp (qgScalaronPosSymOp M alpha hM halpha)
        (qgScalaronPosSymOp_dense M alpha hM halpha)) := by sorry
