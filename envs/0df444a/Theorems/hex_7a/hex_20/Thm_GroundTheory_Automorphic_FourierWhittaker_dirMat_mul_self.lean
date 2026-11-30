-- Prove2me | Theorems.hex_7a.hex_20.Thm_GroundTheory_Automorphic_FourierWhittaker_dirMat_mul_self
-- name    : GroundTheory.Automorphic.FourierWhittaker.dirMat_mul_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:41:06.903127+00:00
-- url     : https://prove2.me/theorems/7a20004e-46b4-5c2d-9ab8-7b8b9d573f86
-- title:
--   Fourier Whittaker: dir Mat mul self
-- statement:
--   The Fourier Whittaker construction uses the dir Mat mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Smooth.lean#L198-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Smooth.lean#L198-L208

import Mathlib
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Definitions.hex_07.hex_52.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Smooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.FourierWhittaker.dirMat_mul_self (k : ℕ) (p : Fin k × BIdx K) :
    dirMat (n := n) k p * dirMat k p = 0 := by sorry
