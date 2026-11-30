-- Prove2me | Theorems.hex_5a.hex_c8.Thm_BookProof_FriedrichsCanonical_qgOneParticleHermite_friedrichs_unique
-- name    : BookProof.FriedrichsCanonical.qgOneParticleHermite_friedrichs_unique
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-03T13:46:16.919992+00:00
-- url     : https://prove2.me/theorems/5ac8b294-7526-4905-8b3c-4464b8f39acd
-- title:
--   `BookProof.FriedrichsCanonical.qgOneParticleHermite_friedrichs_unique` (M alpha : ℝ) (hM : 0 < M) (halpha : 0 < alpha) {Dom' : Submodule ℂ (L2d 1)} (A' : Dom' →ₗ[ℂ] L2d 1) (hA' : I
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFriedrichsCanonical`.
--
--   `BookProof.FriedrichsCanonical.qgOneParticleHermite_friedrichs_unique` (M alpha : ℝ) (hM : 0 < M) (halpha : 0 < alpha) {Dom' : Submodule ℂ (L2d 1)} (A' : Dom' →ₗ[ℂ] L2d 1) (hA' : IsPositiveSelfAdjointExtension (hamCore (scalaronW M alpha) (continuous_scalaronW M alpha) (expBounded_scalaronW M alpha hM)) A') (hform : Dom' ≤ formDomain (qgScalaronPosSymOp M alpha hM halpha)) : Dom' = friedrichsDomain (qgScalaronPosSymOp M alpha hM halpha) ∧ ∀ (x : L2d 1) (hx : x ∈ Dom') (hx' : x ∈ friedrichsDomain (qgScalaronPosSymOp M alpha hM halpha)), A' ⟨x, hx⟩ = friedrichsOp (qgScalaronPosSymOp M alpha hM halpha) (qgScalaronPosSymOp_dense M alpha hM halpha) ⟨x, hx'⟩
--
--   Formalization note: Lean 4 identifier `BookProof.FriedrichsCanonical.qgOneParticleHermite_friedrichs_unique`.

-- Generated from ChapterFriedrichsCanonical.lean — theorem BookProof.FriedrichsCanonical.qgOneParticleHermite_friedrichs_unique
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

theorem BookProof.FriedrichsCanonical.qgOneParticleHermite_friedrichs_unique (M alpha : ℝ) (hM : 0 < M) (halpha : 0 < alpha)
    {Dom' : Submodule ℂ (L2d 1)} (A' : Dom' →ₗ[ℂ] L2d 1)
    (hA' : IsPositiveSelfAdjointExtension
      (hamCore (scalaronW M alpha) (continuous_scalaronW M alpha) (expBounded_scalaronW M alpha hM))
      A')
    (hform : Dom' ≤ formDomain (qgScalaronPosSymOp M alpha hM halpha)) :
    Dom' = friedrichsDomain (qgScalaronPosSymOp M alpha hM halpha) ∧
      ∀ (x : L2d 1) (hx : x ∈ Dom')
        (hx' : x ∈ friedrichsDomain (qgScalaronPosSymOp M alpha hM halpha)),
        A' ⟨x, hx⟩ = friedrichsOp (qgScalaronPosSymOp M alpha hM halpha)
          (qgScalaronPosSymOp_dense M alpha hM halpha) ⟨x, hx'⟩ := by sorry
