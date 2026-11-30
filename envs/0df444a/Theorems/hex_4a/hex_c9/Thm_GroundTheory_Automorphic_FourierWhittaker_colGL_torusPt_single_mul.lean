-- Prove2me | Theorems.hex_4a.hex_c9.Thm_GroundTheory_Automorphic_FourierWhittaker_colGL_torusPt_single_mul
-- name    : GroundTheory.Automorphic.FourierWhittaker.colGL_torusPt_single_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:41:01.173333+00:00
-- url     : https://prove2.me/theorems/4ac9ff13-c818-5ad0-a17b-7fdf37a346b8
-- title:
--   Fourier Whittaker: col GL torus Pt single mul
-- statement:
--   The Fourier Whittaker construction uses the col GL torus Pt single mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Smooth.lean#L309-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Smooth.lean#L309-L312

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

theorem GroundTheory.Automorphic.FourierWhittaker.colGL_torusPt_single_mul (k : ℕ) (hk : k < n) (g : AdelicGLn.AdelicGL K n)
    (p : Fin k × BIdx K) (s : ℝ) :
    colGL k (torusPt (Pi.single p s)) * g = g * oneParam (dirY k g p) s := by sorry
