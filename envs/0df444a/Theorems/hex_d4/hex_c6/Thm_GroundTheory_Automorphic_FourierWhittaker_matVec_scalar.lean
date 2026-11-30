-- Prove2me | Theorems.hex_d4.hex_c6.Thm_GroundTheory_Automorphic_FourierWhittaker_matVec_scalar
-- name    : GroundTheory.Automorphic.FourierWhittaker.matVec_scalar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T23:04:51.581151+00:00
-- url     : https://prove2.me/theorems/d4c634b1-4a35-548e-a470-0e32c11dd777
-- title:
--   Fourier Whittaker: mat Vec scalar
-- statement:
--   The Fourier Whittaker construction uses the mat Vec scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/PartialCoeffBlockGLEqOfVecMulEq.lean#L151-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/PartialCoeffBlockGLEqOfVecMulEq.lean#L151-L157

import Mathlib
import Definitions.hex_07.hex_52.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Smooth
import Definitions.hex_f3.hex_0c.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffBlockGLEqOfVecMulEq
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

theorem GroundTheory.Automorphic.FourierWhittaker.matVec_scalar {k : ℕ} (u : K) (x : Fin k → 𝔸[K]) :
    matVec (Matrix.scalar (Fin k) u) x = fun i => algebraMap K 𝔸[K] u * x i := by sorry
